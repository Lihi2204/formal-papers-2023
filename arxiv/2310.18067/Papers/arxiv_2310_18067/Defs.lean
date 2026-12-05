module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Eryganov, Jaroslav Hrdina, Aleš
   Návrat, "Quantization of Two- and Three-player Cooperative Games Based on QRA",
   arXiv:2310.18067, https://arxiv.org/abs/2310.18067. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.Optimization.GameTheory.SimpleGame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Weighted Majority Examples, Quantum Shapley Value, and Multi-Qubit Protocol Gates

This module formalizes Sections 2 and 3 (`article.tex`, lines 67–268) of Eryganov, Hrdina, and
Návrat, *"Quantization of Two- and Three-player Cooperative Games Based on QRA"*
(`arXiv:2310.18067v1`) under standard Lean axioms:

1. **Section 2 Classical Weighted Majority Examples**:
   the 2-player weighted majority game `(N = {0, 1}, q = 1, w = (1, 1))` with Table 1 pivotal
   player indicators and `50% / 50%` Shapley–Shubik power indices, and the 3-player weighted
   majority game `(N = {0, 1, 2}, q = 2, w = (1, 2, 1))` with Table 2 pivotal indicators across
   all `6` sequential arrival permutations, `1/6, 2/3, 1/6` power indices, and restricted-coalition
   Shapley values of player `0`.
2. **Section 3 Coalition–Qubit Dictionary and Quantum Shapley Value**:
   bijection `coalitionBitEquiv` between coalitions `S : Finset (Fin n)` and bitstrings
   `Fin n → Bool`, computational basis kets `coalitionKet`, Born-rule coalition probabilities
   `coalitionProb`, and the expected restricted-game `quantumShapleyValue`.
3. **Section 3 Quantum Protocol Gate Operators on `QubitSpace n`**:
   single-qubit strategy rotation `strategyGateOp` (`\hat{U}(p)`) and its `2 × 2` matrix
   `strategyMat`, two-qubit EWL entanglement operator `entanglePairOp` (`\hat{J}(\gamma)`) and its
   `4 × 4` matrix `entangleMat2`, wire transposition `swapWireOp`, Hadamard gate `hadamardWireOp`,
   controlled-NOT gate `cnotWireOp`, norm-preservation theorems, and GHZ state generation.

## Main declarations

- `Papers.arxiv_2310_18067.example1Weights`, `Papers.arxiv_2310_18067.example1Game`,
  `Papers.arxiv_2310_18067.example1Game_shapleyShubikIndex_zero`,
  `Papers.arxiv_2310_18067.example1Game_shapleyShubikIndex_one`.
- `Papers.arxiv_2310_18067.example2Weights`, `Papers.arxiv_2310_18067.example2Game`,
  `Papers.arxiv_2310_18067.example2Game_table2_pivotal`,
  `Papers.arxiv_2310_18067.example2Game_shapleyShubikIndex_zero`,
  `Papers.arxiv_2310_18067.example2Game_shapleyShubikIndex_one`,
  `Papers.arxiv_2310_18067.example2Game_shapleyShubikIndex_two`.
- `Papers.arxiv_2310_18067.coalitionToBits`, `Papers.arxiv_2310_18067.bitsToCoalition`,
  `Papers.arxiv_2310_18067.coalitionBitEquiv`, `Papers.arxiv_2310_18067.coalitionKet`,
  `Papers.arxiv_2310_18067.coalitionProb`, `Papers.arxiv_2310_18067.sum_coalitionProb_eq_one`,
  `Papers.arxiv_2310_18067.quantumShapleyValue`,
  `Papers.arxiv_2310_18067.quantumShapleyValue_fin_two`,
  `Papers.arxiv_2310_18067.quantumShapleyValue_example2_zero`.
- `Papers.arxiv_2310_18067.strategyGateOp`, `Papers.arxiv_2310_18067.strategyMat`,
  `Papers.arxiv_2310_18067.entanglePairOp`, `Papers.arxiv_2310_18067.entangleMat2`,
  `Papers.arxiv_2310_18067.swapWireOp`, `Papers.arxiv_2310_18067.hadamardWireOp`,
  `Papers.arxiv_2310_18067.cnotWireOp`, `Papers.arxiv_2310_18067.ghz_three_ket`.

## Source correspondence

- `article.tex` (`arXiv:2310.18067v1`):
  - Section 2, Example 1 (`\label{priklad1}`, lines 91–104, Table 1): `example1Weights`,
    `example1Game`, `example1Game_table1_pivotal`, `example1Game_shapleyShubikIndex_zero`,
    `example1Game_shapleyShubikIndex_one`.
  - Section 2, Example 2 (`\label{priklad2}`, lines 106–126, Table 2): `example2Weights`,
    `example2Game`, `example2Game_table2_pivotal`, `example2Game_shapleyShubikIndex_zero`,
    `example2Game_shapleyShubikIndex_one`, `example2Game_shapleyShubikIndex_two`,
    `shapleyValue_restrictGame_example2_singleton_zero`,
    `shapleyValue_restrictGame_example2_pair_zero_one`,
    `shapleyValue_restrictGame_example2_pair_zero_two`,
    `shapleyValue_restrictGame_example2_univ_zero`.
  - Section 3, coalition–qubit identification and quantum Shapley value (lines 131–138, 178–181,
    265): `coalitionToBits`, `bitsToCoalition`, `coalitionBitEquiv`, `coalitionKet`,
    `coalitionProb`, `sum_coalitionProb_eq_one`, `quantumShapleyValue`,
    `quantumShapleyValue_coalitionKet_univ`, `quantumShapleyValue_fin_two`,
    `quantumShapleyValue_example2_zero`.
  - Section 3.1–3.2, protocol gate operators (lines 155–169, 234–258): `strategyGateOp`,
    `strategyMat`, `entanglePairOp`, `entangleMat2`, `swapWireOp`, `hadamardWireOp`, `cnotWireOp`,
    `ghz_three_ket`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_18067

open GameTheory.Coalition
open scoped InnerProductSpace

/-! ### 1. Section 2 classical weighted majority games (Examples 1 and 2) -/

/-- Player weight vector `w = (1, 1)` for the 2-player weighted majority game in Section 2,
Example 1. -/
def example1Weights : Fin 2 → ℝ := ![1, 1]

@[simp, grind =]
theorem example1Weights_zero : example1Weights 0 = 1 := by
  rfl

@[simp, grind =]
theorem example1Weights_one : example1Weights 1 = 1 := by
  rfl

/-- Two-player weighted majority simple game `(N = Fin 2, q = 1, w = (1, 1))` from Section 2,
Example 1. -/
def example1Game : SimpleGame (Fin 2) :=
  SimpleGame.ofWeightedMajority 1 example1Weights zero_lt_one
    (fun i ↦ by fin_cases i <;> norm_num [example1Weights])
    (by rw [Fin.sum_univ_two]; norm_num)

@[simp, grind =]
theorem mem_example1Game_winning_iff {S : Finset (Fin 2)} :
    S ∈ example1Game.winning ↔ 1 ≤ ∑ i ∈ S, example1Weights i :=
  SimpleGame.mem_ofWeightedMajority_iff

/-- In `example1Game`, a coalition is winning if and only if it is nonempty. -/
theorem mem_example1Game_winning_iff_nonempty {S : Finset (Fin 2)} :
    S ∈ example1Game.winning ↔ S.Nonempty := by
  have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
    revert S
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp [Fin.sum_univ_two]

/-- Complete verification of Table 1 (`article.tex:92-101`): for arrival order `(1, 2)` (`1`),
player `0` is pivotal and player `1` is not; for arrival order `(2, 1)` (`Equiv.swap 0 1`),
player `0` is not pivotal and player `1` is pivotal. -/
theorem example1Game_table1_pivotal :
    example1Game.IsPivotal (arrivalPredecessors 1 0) 0 ∧
      ¬ example1Game.IsPivotal (arrivalPredecessors 1 1) 1 ∧
      ¬ example1Game.IsPivotal (arrivalPredecessors (Equiv.swap 0 1) 0) 0 ∧
      example1Game.IsPivotal (arrivalPredecessors (Equiv.swap 0 1) 1) 1 := by
  have hp10 : arrivalPredecessors (1 : Equiv.Perm (Fin 2)) 0 = ∅ := by
    ext j; rw [mem_arrivalPredecessors_iff]; fin_cases j <;> decide
  have hp11 : arrivalPredecessors (1 : Equiv.Perm (Fin 2)) 1 = {0} := by
    ext j; rw [mem_arrivalPredecessors_iff]; fin_cases j <;> decide
  have hps0 : arrivalPredecessors (Equiv.swap (0 : Fin 2) 1) 0 = {1} := by
    ext j; rw [mem_arrivalPredecessors_iff]; fin_cases j <;> decide
  have hps1 : arrivalPredecessors (Equiv.swap (0 : Fin 2) 1) 1 = ∅ := by
    ext j; rw [mem_arrivalPredecessors_iff]; fin_cases j <;> decide
  simp only [SimpleGame.isPivotal_iff, mem_example1Game_winning_iff_nonempty, hp10, hp11, hps0,
    hps1, Finset.not_nonempty_empty, not_false_eq_true, Finset.insert_nonempty, and_self,
    Finset.singleton_nonempty, not_true_eq_false, false_and]

/-- In Example 1, player `0` has Shapley–Shubik power index `1 / 2` (`50%`). -/
theorem example1Game_shapleyShubikIndex_zero :
    example1Game.shapleyShubikIndex 0 = 1 / 2 := by
  rw [SimpleGame.shapleyShubikIndex_def, shapleyValue_fin_two]
  have h0 : ({0} : Finset (Fin 2)) ∈ example1Game.winning :=
    mem_example1Game_winning_iff_nonempty.mpr (Finset.singleton_nonempty 0)
  have h1 : ({1 - (0 : Fin 2)} : Finset (Fin 2)) ∈ example1Game.winning :=
    mem_example1Game_winning_iff_nonempty.mpr (Finset.singleton_nonempty _)
  rw [SimpleGame.toGame_of_mem h0, SimpleGame.toGame_empty, SimpleGame.toGame_univ,
    SimpleGame.toGame_of_mem h1]
  norm_num

/-- In Example 1, player `1` has Shapley–Shubik power index `1 / 2` (`50%`). -/
theorem example1Game_shapleyShubikIndex_one :
    example1Game.shapleyShubikIndex 1 = 1 / 2 := by
  have hsum := example1Game.sum_shapleyShubikIndex_eq_one
  rw [Fin.sum_univ_two, example1Game_shapleyShubikIndex_zero] at hsum
  linarith

/-- Player weight vector `w = (1, 2, 1)` for the 3-player weighted majority game in Section 2,
Example 2. -/
def example2Weights : Fin 3 → ℝ := ![1, 2, 1]

@[simp, grind =]
theorem example2Weights_zero : example2Weights 0 = 1 := by
  rfl

@[simp, grind =]
theorem example2Weights_one : example2Weights 1 = 2 := by
  rfl

@[simp, grind =]
theorem example2Weights_two : example2Weights 2 = 1 := by
  rfl

/-- Three-player weighted majority simple game `(N = Fin 3, q = 2, w = (1, 2, 1))` from Section 2,
Example 2. -/
def example2Game : SimpleGame (Fin 3) :=
  SimpleGame.ofWeightedMajority 2 example2Weights zero_lt_two
    (fun i ↦ by fin_cases i <;> norm_num [example2Weights])
    (by rw [Fin.sum_univ_three]; norm_num)

@[simp, grind =]
theorem mem_example2Game_winning_iff {S : Finset (Fin 3)} :
    S ∈ example2Game.winning ↔ 2 ≤ ∑ i ∈ S, example2Weights i :=
  SimpleGame.mem_ofWeightedMajority_iff

/-- Exact Boolean characterization of winning coalitions in `example2Game`: `S` has weight at least
`2` if and only if player `1` belongs to `S` or both players `0` and `2` belong to `S`. -/
theorem mem_example2Game_winning_iff_mem {S : Finset (Fin 3)} :
    S ∈ example2Game.winning ↔ (1 : Fin 3) ∈ S ∨ ((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
  have hcases :
      S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
        S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = Finset.univ := by
    revert S
    decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · norm_num [mem_example2Game_winning_iff]
  · norm_num [mem_example2Game_winning_iff]
  · norm_num [mem_example2Game_winning_iff]
  · simp [mem_example2Game_winning_iff]
  · norm_num [mem_example2Game_winning_iff]
  · simp [mem_example2Game_winning_iff]
  · simp only [mem_example2Game_winning_iff, Fin.sum_univ_three, example2Weights_zero,
      example2Weights_one, example2Weights_two, Finset.mem_univ]
    norm_num

/-- Arrival permutation `(1, 2, 3)` (`![0, 1, 2]`) of `Fin 3`. -/
def perm012 : Equiv.Perm (Fin 3) := 1

/-- Arrival permutation `(1, 3, 2)` (`![0, 2, 1]`) of `Fin 3`. -/
def perm021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Arrival permutation `(2, 1, 3)` (`![1, 0, 2]`) of `Fin 3`. -/
def perm102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Arrival permutation `(2, 3, 1)` (`![1, 2, 0]`) of `Fin 3`. -/
def perm120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Arrival permutation `(3, 1, 2)` (`![2, 0, 1]`) of `Fin 3`. -/
def perm201 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Arrival permutation `(3, 2, 1)` (`![2, 1, 0]`) of `Fin 3`. -/
def perm210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma isPivotal_example2_iff (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    example2Game.IsPivotal (arrivalPredecessors σ i) i ↔
      ¬ (σ.symm 1 < σ.symm i ∨ (σ.symm 0 < σ.symm i ∧ σ.symm 2 < σ.symm i)) ∧
        ((1 = i ∨ σ.symm 1 < σ.symm i) ∨
          ((0 = i ∨ σ.symm 0 < σ.symm i) ∧ (2 = i ∨ σ.symm 2 < σ.symm i))) := by
  rw [SimpleGame.isPivotal_iff, mem_example2Game_winning_iff_mem,
    mem_example2Game_winning_iff_mem]
  simp only [Finset.mem_insert, mem_arrivalPredecessors_iff]

/-- Complete verification of all `6 × 3 = 18` entries of Table 2 (`article.tex:109-122`) across the
six sequential arrival permutations `(1,2,3)`, `(1,3,2)`, `(2,1,3)`, `(2,3,1)`, `(3,1,2)`, and
`(3,2,1)` of `Fin 3`. -/
theorem example2Game_table2_pivotal :
    (¬ example2Game.IsPivotal (arrivalPredecessors perm012 0) 0 ∧
      example2Game.IsPivotal (arrivalPredecessors perm012 1) 1 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm012 2) 2) ∧
    (¬ example2Game.IsPivotal (arrivalPredecessors perm021 0) 0 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm021 1) 1 ∧
      example2Game.IsPivotal (arrivalPredecessors perm021 2) 2) ∧
    (¬ example2Game.IsPivotal (arrivalPredecessors perm102 0) 0 ∧
      example2Game.IsPivotal (arrivalPredecessors perm102 1) 1 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm102 2) 2) ∧
    (¬ example2Game.IsPivotal (arrivalPredecessors perm120 0) 0 ∧
      example2Game.IsPivotal (arrivalPredecessors perm120 1) 1 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm120 2) 2) ∧
    (example2Game.IsPivotal (arrivalPredecessors perm201 0) 0 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm201 1) 1 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm201 2) 2) ∧
    (¬ example2Game.IsPivotal (arrivalPredecessors perm210 0) 0 ∧
      example2Game.IsPivotal (arrivalPredecessors perm210 1) 1 ∧
      ¬ example2Game.IsPivotal (arrivalPredecessors perm210 2) 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (rw [isPivotal_example2_iff]; decide)

private lemma univ_perm_fin_three :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {perm012, perm021, perm102, perm120, perm201, perm210} := by
  decide

/-- In Example 2, player `0` (Player 1) has Shapley–Shubik power index `1 / 6`. -/
theorem example2Game_shapleyShubikIndex_zero :
    example2Game.shapleyShubikIndex 0 = 1 / 6 := by
  classical
  rw [example2Game.shapleyShubikIndex_eq_card_pivotal_div_factorial 0]
  have hfilt : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 3) ↦ example2Game.IsPivotal (arrivalPredecessors σ 0) 0) =
        {perm201} := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_singleton]
    have hcases :
        σ = perm012 ∨ σ = perm021 ∨ σ = perm102 ∨ σ = perm120 ∨ σ = perm201 ∨ σ = perm210 := by
      revert σ; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ (example2Game_table2_pivotal.1.1 h.2).elim,
        fun h ↦ absurd h (by decide : perm012 ≠ perm201)⟩
    · exact ⟨fun h ↦ (example2Game_table2_pivotal.2.1.1 h.2).elim,
        fun h ↦ absurd h (by decide : perm021 ≠ perm201)⟩
    · exact ⟨fun h ↦ (example2Game_table2_pivotal.2.2.1.1 h.2).elim,
        fun h ↦ absurd h (by decide : perm102 ≠ perm201)⟩
    · exact ⟨fun h ↦ (example2Game_table2_pivotal.2.2.2.1.1 h.2).elim,
        fun h ↦ absurd h (by decide : perm120 ≠ perm201)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, example2Game_table2_pivotal.2.2.2.2.1.1⟩⟩
    · exact ⟨fun h ↦ (example2Game_table2_pivotal.2.2.2.2.2.1 h.2).elim,
        fun h ↦ absurd h (by decide : perm210 ≠ perm201)⟩
  rw [hfilt, Finset.card_singleton, Fintype.card_fin, Nat.factorial]
  norm_num

/-- In Example 2, player `2` (Player 3) has Shapley–Shubik power index `1 / 6`. -/
theorem example2Game_shapleyShubikIndex_two :
    example2Game.shapleyShubikIndex 2 = 1 / 6 := by
  have hsymm : example2Game.shapleyShubikIndex 0 = example2Game.shapleyShubikIndex 2 := by
    rw [SimpleGame.shapleyShubikIndex_def, SimpleGame.shapleyShubikIndex_def]
    refine shapleyValue_eq_of_swap_invariant fun S ↦ ?_
    have hiff : S.map (Equiv.swap (0 : Fin 3) 2).toEmbedding ∈ example2Game.winning ↔
        S ∈ example2Game.winning := by
      rw [mem_example2Game_winning_iff_mem, mem_example2Game_winning_iff_mem]
      have hswap_symm : (Equiv.swap (0 : Fin 3) 2).symm = Equiv.swap 0 2 := by
        ext k; fin_cases k <;> decide
      simp only [Finset.mem_map_equiv, hswap_symm]
      have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
      have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
      rw [h1, h0, h2, and_comm]
    by_cases hS : S ∈ example2Game.winning
    · rw [SimpleGame.toGame_of_mem (hiff.mpr hS), SimpleGame.toGame_of_mem hS]
    · rw [SimpleGame.toGame_of_notMem (mt hiff.mp hS), SimpleGame.toGame_of_notMem hS]
  rw [← hsymm, example2Game_shapleyShubikIndex_zero]

/-- In Example 2, player `1` (Player 2) has Shapley–Shubik power index `2 / 3`. -/
theorem example2Game_shapleyShubikIndex_one :
    example2Game.shapleyShubikIndex 1 = 2 / 3 := by
  have hsum := example2Game.sum_shapleyShubikIndex_eq_one
  rw [Fin.sum_univ_three, example2Game_shapleyShubikIndex_zero,
    example2Game_shapleyShubikIndex_two] at hsum
  linarith

/-- Restricted-game Shapley value of player `0` on `{0}` in `example2Game` vanishes. -/
theorem shapleyValue_restrictGame_example2_singleton_zero
    (h0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {0}) ⟨0, h0⟩ = 0 := by
  have h0' : (⟨0, h0⟩ : ({0} : Finset (Fin 3))) = ⟨0, Finset.mem_singleton_self 0⟩ := rfl
  rw [h0', shapleyValue_restrictGame_singleton_of_empty_eq_zero example2Game.toGame_empty]
  exact SimpleGame.toGame_of_notMem (by rw [mem_example2Game_winning_iff_mem]; decide)

/-- Restricted-game Shapley value of player `0` on `{0, 1}` in `example2Game` vanishes, since
player `0` is a null player in the subgame on `{0, 1}`. -/
theorem shapleyValue_restrictGame_example2_pair_zero_one
    (h0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {0, 1}) ⟨0, h0⟩ = 0 := by
  refine shapleyValue_eq_zero_of_forall_insert_eq fun U hU ↦ ?_
  simp only [restrictGame_apply, Finset.map_insert, Function.Embedding.coe_subtype]
  set T := U.map (Function.Embedding.subtype (· ∈ ({0, 1} : Finset (Fin 3))))
  have h0T : (0 : Fin 3) ∉ T := by
    simpa [T] using hU
  have hTsub : T ⊆ {1} := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | h1
    · exact (h0T hx).elim
    · exact h1
  rcases Finset.subset_singleton_iff.mp hTsub with hT | hT
  · have hn1 : insert (0 : Fin 3) ∅ ∉ example2Game.winning := by
      rw [mem_example2Game_winning_iff_mem]; decide
    rw [hT, SimpleGame.toGame_of_notMem hn1, SimpleGame.toGame_empty]
  · have hw1 : ({1} : Finset (Fin 3)) ∈ example2Game.winning := by
      rw [mem_example2Game_winning_iff_mem]; decide
    have hw01 : insert (0 : Fin 3) {1} ∈ example2Game.winning :=
      example2Game.mono (Finset.subset_insert 0 {1}) hw1
    rw [hT, SimpleGame.toGame_of_mem hw01, SimpleGame.toGame_of_mem hw1]

/-- Restricted-game Shapley value of player `0` on `{0, 2}` in `example2Game` equals `1 / 2`. -/
theorem shapleyValue_restrictGame_example2_pair_zero_two
    (h0 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {0, 2}) ⟨0, h0⟩ = 1 / 2 := by
  let S : Finset (Fin 3) := {0, 2}
  let x0 : S := ⟨0, h0⟩
  let x2 : S := ⟨2, by simp [S]⟩
  have hsum := sum_shapleyValue (restrictGame example2Game.toGame S)
  have huniv_S : (Finset.univ : Finset S) = {x0, x2} := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simpa [S, x0, x2] using hy
  have hne : x0 ≠ x2 := fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num [x0, x2] at hv
  have hsymm : shapleyValue (restrictGame example2Game.toGame S) x0 =
      shapleyValue (restrictGame example2Game.toGame S) x2 := by
    refine shapleyValue_eq_of_swap_invariant fun U ↦ ?_
    simp only [restrictGame_apply]
    by_cases hU : U = Finset.univ
    · subst hU
      have hmap : (Finset.univ : Finset S).map (Equiv.swap x0 x2).toEmbedding = Finset.univ := by
        ext z; simp
      rw [hmap]
    · have hcard : U.card < 2 := by
        have hle := Finset.card_le_univ U
        have hlt : U.card ≠ Fintype.card S := fun hc ↦
          hU (Finset.eq_univ_of_card U hc)
        have hScard : Fintype.card S = 2 := by
          rw [Fintype.card_coe]
          decide
        omega
      have hn1 : U.map (Function.Embedding.subtype (· ∈ S)) ∉ example2Game.winning := by
        intro hw
        rw [mem_example2Game_winning_iff_mem] at hw
        rcases hw with h1 | ⟨h0m, h2m⟩
        · rcases Finset.mem_map.mp h1 with ⟨⟨y, hy⟩, _, hy1⟩
          simp only [Function.Embedding.coe_subtype] at hy1
          subst hy1
          exact absurd hy (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)))
        · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ U.map (Function.Embedding.subtype (· ∈ S)) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact h0m
            · exact (Finset.mem_singleton.mp hz2) ▸ h2m
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_map] at hc2
          have h2card : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
      have hn2 : (U.map (Equiv.swap x0 x2).toEmbedding).map
          (Function.Embedding.subtype (· ∈ S)) ∉ example2Game.winning := by
        intro hw
        rw [mem_example2Game_winning_iff_mem] at hw
        rcases hw with h1 | ⟨h0m, h2m⟩
        · rcases Finset.mem_map.mp h1 with ⟨⟨y, hy⟩, _, hy1⟩
          simp only [Function.Embedding.coe_subtype] at hy1
          subst hy1
          exact absurd hy (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)))
        · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
              (U.map (Equiv.swap x0 x2).toEmbedding).map
                (Function.Embedding.subtype (· ∈ S)) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact h0m
            · exact (Finset.mem_singleton.mp hz2) ▸ h2m
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_map] at hc2
          have h2card : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
      rw [SimpleGame.toGame_of_notMem hn2, SimpleGame.toGame_of_notMem hn1]
  have hwS : S ∈ example2Game.winning := by
    rw [mem_example2Game_winning_iff_mem]
    exact Or.inr ⟨by simp [S], by simp [S]⟩
  rw [restrictGame_univ, restrictGame_empty, SimpleGame.toGame_of_mem hwS,
    SimpleGame.toGame_empty, sub_zero, huniv_S, Finset.sum_pair hne, ← hsymm] at hsum
  linarith

/-- Restricted-game Shapley value of player `0` on `Finset.univ` in `example2Game` equals
`1 / 6`. -/
theorem shapleyValue_restrictGame_example2_univ_zero
    (h0 : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame Finset.univ) ⟨0, h0⟩ = 1 / 6 := by
  rw [shapleyValue_restrictGame_univ, ← SimpleGame.shapleyShubikIndex_def]
  exact example2Game_shapleyShubikIndex_zero

/-! ### 2. Section 3 coalition–qubit dictionary and quantum Shapley value -/

/-- Characteristic bitstring `a : Fin n → Bool` of a coalition `S : Finset (Fin n)`, setting
`a i = true` iff `i ∈ S` (`article.tex:131-134`). -/
def coalitionToBits {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

theorem coalitionToBits_def {n : ℕ} (S : Finset (Fin n)) :
    coalitionToBits S = fun i ↦ decide (i ∈ S) := by
  rfl

@[simp, grind =]
theorem coalitionToBits_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    coalitionToBits S i = decide (i ∈ S) := by
  rfl

@[simp]
theorem coalitionToBits_empty {n : ℕ} :
    coalitionToBits (∅ : Finset (Fin n)) = fun _ ↦ false := by
  ext i
  simp

@[simp]
theorem coalitionToBits_univ {n : ℕ} :
    coalitionToBits (Finset.univ : Finset (Fin n)) = fun _ ↦ true := by
  ext i
  simp

/-- Inverse map sending an `n`-bit string `a : Fin n → Bool` to the coalition `{i | a i = true}`. -/
def bitsToCoalition {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ a i = true)

theorem bitsToCoalition_def {n : ℕ} (a : Fin n → Bool) :
    bitsToCoalition a = Finset.univ.filter (fun i ↦ a i = true) := by
  rfl

@[simp, grind =]
theorem mem_bitsToCoalition_iff {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    i ∈ bitsToCoalition a ↔ a i = true := by
  simp [bitsToCoalition]

/-- Canonical bijection `Finset (Fin n) ≃ (Fin n → Bool)` identifying coalitions of `n` players
with computational basis bitstrings (`article.tex:131-134`). -/
def coalitionBitEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := coalitionToBits
  invFun := bitsToCoalition
  left_inv S := by ext i; simp
  right_inv a := by ext i; simp

@[simp, grind =]
theorem coalitionBitEquiv_apply {n : ℕ} (S : Finset (Fin n)) :
    coalitionBitEquiv n S = coalitionToBits S := by
  rfl

@[simp, grind =]
theorem coalitionBitEquiv_symm_apply {n : ℕ} (a : Fin n → Bool) :
    (coalitionBitEquiv n).symm a = bitsToCoalition a := by
  rfl

/-- Computational basis ket `|a_1 ... a_n⟩ ∈ QubitSpace n` representing coalition `S`. -/
noncomputable def coalitionKet {n : ℕ} (S : Finset (Fin n)) : QuantumInformation.QubitSpace n :=
  QuantumInformation.ket (coalitionToBits S)

theorem coalitionKet_def {n : ℕ} (S : Finset (Fin n)) :
    coalitionKet S = QuantumInformation.ket (coalitionToBits S) := by
  rfl

@[simp]
theorem inner_coalitionKet_left {n : ℕ} (S : Finset (Fin n))
    (ψ : QuantumInformation.QubitSpace n) :
    ⟪coalitionKet S, ψ⟫_ℂ = ψ.ofLp (coalitionToBits S) := by
  rw [coalitionKet_def, QuantumInformation.inner_ket_left]

/-- Every `coalitionKet S` is a normalized quantum state (`‖coalitionKet S‖ = 1`). -/
theorem isNormalizedState_coalitionKet {n : ℕ} (S : Finset (Fin n)) :
    QuantumInformation.IsNormalizedState (coalitionKet S) := by
  rw [QuantumInformation.isNormalizedState_iff, coalitionKet_def, QuantumInformation.ket_def]
  simp

/-- Born-rule probability `p(S) = |⟨a_1 ... a_n | ψ⟩|^2` of coalition `S` occurring in quantum
state `ψ : QubitSpace n` (`article.tex:180, 265`). -/
noncomputable def coalitionProb {n : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (S : Finset (Fin n)) : ℝ :=
  ‖⟪coalitionKet S, ψ⟫_ℂ‖ ^ 2

theorem coalitionProb_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) (S : Finset (Fin n)) :
    coalitionProb ψ S = ‖⟪coalitionKet S, ψ⟫_ℂ‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem coalitionProb_eq_norm_sq_ofLp {n : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (S : Finset (Fin n)) :
    coalitionProb ψ S = ‖ψ.ofLp (coalitionToBits S)‖ ^ 2 := by
  rw [coalitionProb_def, inner_coalitionKet_left]

theorem coalitionProb_nonneg {n : ℕ} (ψ : QuantumInformation.QubitSpace n) (S : Finset (Fin n)) :
    0 ≤ coalitionProb ψ S :=
  sq_nonneg _

/-- Summing `coalitionProb ψ S` over all coalitions `S ⊆ Fin n` recovers `‖ψ‖ ^ 2`. -/
theorem sum_coalitionProb_eq_norm_sq {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    ∑ S : Finset (Fin n), coalitionProb ψ S = ‖ψ‖ ^ 2 := by
  simp_rw [coalitionProb_eq_norm_sq_ofLp]
  have hbij := Equiv.sum_comp (coalitionBitEquiv n) (fun a ↦ ‖ψ.ofLp a‖ ^ 2)
  simpa only [coalitionBitEquiv_apply, PiLp.norm_sq_eq_of_L2] using hbij

/-- For any normalized `n`-qubit state `ψ`, the coalition probabilities `coalitionProb ψ S` sum to
`1` across all coalitions `S : Finset (Fin n)`. -/
theorem sum_coalitionProb_eq_one {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ S : Finset (Fin n), coalitionProb ψ S = 1 := by
  rw [QuantumInformation.isNormalizedState_iff] at hψ
  rw [sum_coalitionProb_eq_norm_sq, hψ, one_pow]

/-- Quantum Shapley value `\tilde{φ}_i = ∑_{S ⊆ N : i ∈ S} p(S) φ_i(S, v_S)` of player `i` in an
`n`-player cooperative game `v` evaluated in quantum state `ψ` (`article.tex:179, 265`). -/
noncomputable def quantumShapleyValue {n : ℕ} (v : Finset (Fin n) → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n),
    if hi : i ∈ S then coalitionProb ψ S * shapleyValue (restrictGame v S) ⟨i, hi⟩ else 0

theorem quantumShapleyValue_def {n : ℕ} (v : Finset (Fin n) → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (i : Fin n) :
    quantumShapleyValue v ψ i =
      ∑ S : Finset (Fin n),
        if hi : i ∈ S then coalitionProb ψ S * shapleyValue (restrictGame v S) ⟨i, hi⟩ else 0 := by
  rfl

/-- Classical recovery: at any unit-phase multiple `c • coalitionKet Finset.univ` (`‖c‖ = 1`) of
the deterministic grand-coalition state `|1...1⟩`, `quantumShapleyValue` coincides with the
classical `shapleyValue`. -/
theorem quantumShapleyValue_coalitionKet_univ {n : ℕ} (v : Finset (Fin n) → ℝ)
    {c : ℂ} (hc : ‖c‖ = 1) (i : Fin n) :
    quantumShapleyValue v (c • coalitionKet Finset.univ) i = shapleyValue v i := by
  rw [quantumShapleyValue_def]
  have hprob : ∀ S : Finset (Fin n),
      coalitionProb (c • coalitionKet Finset.univ) S = if S = Finset.univ then 1 else 0 := by
    intro S
    rw [coalitionProb_eq_norm_sq_ofLp, coalitionKet_def, PiLp.smul_apply,
      QuantumInformation.ket_apply, smul_eq_mul, norm_mul, hc, one_mul]
    have hinj : coalitionToBits S = (fun _ ↦ true) ↔ S = Finset.univ := by
      rw [← coalitionToBits_univ]
      simpa only [coalitionBitEquiv_apply] using (coalitionBitEquiv n).apply_eq_iff_eq
    by_cases hS : S = Finset.univ
    · subst hS; simp
    · have hneq : coalitionToBits S ≠ (fun _ ↦ true) := hinj.not.mpr hS
      simp [hneq, hS]
  have hsum : (∑ S : Finset (Fin n),
        if hi : i ∈ S then
          coalitionProb (c • coalitionKet Finset.univ) S *
            shapleyValue (restrictGame v S) ⟨i, hi⟩
        else 0) =
      ∑ S : Finset (Fin n),
        if S = Finset.univ then
          shapleyValue (restrictGame v Finset.univ) ⟨i, Finset.mem_univ i⟩
        else 0 :=
    Finset.sum_congr rfl fun S _ ↦ by
      rw [hprob S]
      by_cases hS : S = Finset.univ
      · subst hS; simp
      · simp [hS]
  rw [hsum, Finset.sum_ite_eq' Finset.univ Finset.univ]
  simp [shapleyValue_restrictGame_univ]

/-- Two-player expansion of `quantumShapleyValue` for zero-normalized games (`v ∅ = 0`):
`\tilde{φ}_i = p({i}) v({i}) + p(N) φ_i(N, v)` (`article.tex:590-601`). -/
theorem quantumShapleyValue_fin_two {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (ψ : QuantumInformation.QubitSpace 2) (i : Fin 2) :
    quantumShapleyValue v ψ i =
      coalitionProb ψ {i} * v {i} + coalitionProb ψ Finset.univ * shapleyValue v i := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  rw [quantumShapleyValue_def, huniv]
  fin_cases i
  · dsimp only
    rw [Fin.zero_eta]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
    have hnot1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [Finset.notMem_empty, ↓reduceDIte, hmem0, hnot1, Finset.mem_univ,
      shapleyValue_restrictGame_singleton_of_empty_eq_zero h0, shapleyValue_restrictGame_univ,
      zero_add]
  · dsimp only
    rw [Fin.mk_one]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hnot0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have hmem1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
    simp only [Finset.notMem_empty, ↓reduceDIte, hnot0, hmem1, Finset.mem_univ,
      shapleyValue_restrictGame_singleton_of_empty_eq_zero h0, shapleyValue_restrictGame_univ,
      zero_add]

/-- Three-player Example 2 expansion of `quantumShapleyValue` at player `0`:
`quantumShapleyValue example2Game.toGame ψ 0 = (1/2) * p({0, 2}) + (1/6) * p(Finset.univ)`. -/
theorem quantumShapleyValue_example2_zero (ψ : QuantumInformation.QubitSpace 3) :
    quantumShapleyValue example2Game.toGame ψ 0 =
      (1 / 2 : ℝ) * coalitionProb ψ {0, 2} + (1 / 6 : ℝ) * coalitionProb ψ Finset.univ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by decide
  rw [quantumShapleyValue_def, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hm0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by decide
  have hn1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hn2 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hm01 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have hm02 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
  have hn12 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  simp only [Finset.notMem_empty, ↓reduceDIte, hm0, hn1, hn2, hm01, hm02, hn12, Finset.mem_univ,
    shapleyValue_restrictGame_example2_singleton_zero,
    shapleyValue_restrictGame_example2_pair_zero_one,
    shapleyValue_restrictGame_example2_pair_zero_two,
    shapleyValue_restrictGame_example2_univ_zero]
  ring

/-! ### 3. Section 3 quantum gate operators on `QubitSpace n` -/

/-- Single-qubit strategy rotation matrix `\hat{U}(p) = [[cos p, sin p], [-sin p, cos p]]`
(`article.tex:165-168`). -/
noncomputable def strategyMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => Real.cos p
    | 0, 1 => Real.sin p
    | 1, 0 => -(Real.sin p : ℂ)
    | 1, 1 => Real.cos p

@[simp, grind =] theorem strategyMat_zero_zero (p : ℝ) : strategyMat p 0 0 = Real.cos p := by rfl
@[simp, grind =] theorem strategyMat_zero_one (p : ℝ) : strategyMat p 0 1 = Real.sin p := by rfl
@[simp, grind =] theorem strategyMat_one_zero (p : ℝ) : strategyMat p 1 0 = -Real.sin p := by rfl
@[simp, grind =] theorem strategyMat_one_one (p : ℝ) : strategyMat p 1 1 = Real.cos p := by rfl

/-- Single-qubit strategy operator `\hat{U}_i(p)` acting on wire `i : Fin n` of `QubitSpace n`
(`article.tex:165-168`). -/
noncomputable def strategyGateOp {n : ℕ} (i : Fin n) (p : ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    (Real.cos p : ℂ) * ψ.ofLp x +
      (if x i then -(Real.sin p : ℂ) else (Real.sin p : ℂ)) *
        ψ.ofLp (QuantumInformation.bitFlip i x)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp, grind =]
theorem strategyGateOp_apply {n : ℕ} (i : Fin n) (p : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (strategyGateOp i p ψ).ofLp x =
      (Real.cos p : ℂ) * ψ.ofLp x +
        (if x i then -(Real.sin p : ℂ) else (Real.sin p : ℂ)) *
          ψ.ofLp (QuantumInformation.bitFlip i x) := by
  rfl

/-- Action of `strategyGateOp i p` on a computational basis ket `ket a`: rotates wire `i` into
`cos p • ket a + (if a i then sin p else -sin p) • ket (bitFlip i a)`. -/
theorem strategyGateOp_ket {n : ℕ} (i : Fin n) (p : ℝ) (a : Fin n → Bool) :
    strategyGateOp i p (QuantumInformation.ket a) =
      (Real.cos p : ℂ) • QuantumInformation.ket a +
        (if a i then (Real.sin p : ℂ) else -(Real.sin p : ℂ)) •
          QuantumInformation.ket (QuantumInformation.bitFlip i a) := by
  ext x
  simp only [strategyGateOp_apply, PiLp.add_apply, PiLp.smul_apply, QuantumInformation.ket_apply,
    smul_eq_mul]
  have hflip_eq : QuantumInformation.bitFlip i x = a ↔ x = QuantumInformation.bitFlip i a :=
    ⟨fun h ↦ by rw [← h, QuantumInformation.bitFlip_bitFlip],
      fun h ↦ by rw [h, QuantumInformation.bitFlip_bitFlip]⟩
  by_cases hxa : x = a
  · subst hxa
    have hne : QuantumInformation.bitFlip i x ≠ x := fun h ↦ by
      have hi := congrFun h i
      rw [QuantumInformation.bitFlip_same] at hi
      cases x i <;> simp at hi
    simp [hne, Ne.symm hne]
  · by_cases hxf : x = QuantumInformation.bitFlip i a
    · subst hxf
      simp only [hxa, ↓reduceIte, mul_zero, zero_add, QuantumInformation.bitFlip_bitFlip, mul_one,
        QuantumInformation.bitFlip_same]
      cases a i <;> simp
    · simp [hxa, hxf, hflip_eq.not.mpr hxf]

/-- Matrix compatibility of `strategyGateOp 0 p` on 1-qubit basis kets with `strategyMat p`. -/
theorem inner_ket_strategyGateOp_eq_strategyMat (p : ℝ) (r c : Fin 2) :
    ⟪QuantumInformation.ket (fun _ : Fin 1 ↦ decide (r = 1)),
      strategyGateOp 0 p (QuantumInformation.ket (fun _ : Fin 1 ↦ decide (c = 1)))⟫_ℂ =
        strategyMat p r c := by
  rw [QuantumInformation.inner_ket_left, strategyGateOp_apply]
  fin_cases r <;> fin_cases c <;>
    simp [QuantumInformation.ket_apply, QuantumInformation.bitFlip_apply, strategyMat,
      funext_iff, Fin.forall_fin_one]

/-- Unitarity (norm preservation) of `strategyGateOp i p` on `QubitSpace n`. -/
@[simp]
theorem norm_strategyGateOp {n : ℕ} (i : Fin n) (p : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖strategyGateOp i p ψ‖ = ‖ψ‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hflip1 := Equiv.sum_comp (QuantumInformation.bitFlipEquiv i)
    (fun x ↦ ‖(strategyGateOp i p ψ).ofLp x‖ ^ 2)
  simp only [QuantumInformation.bitFlipEquiv_apply] at hflip1
  have hflip := Equiv.sum_comp (QuantumInformation.bitFlipEquiv i) fun x ↦ ‖ψ.ofLp x‖ ^ 2
  simp only [QuantumInformation.bitFlipEquiv_apply] at hflip
  have hdouble : 2 * ∑ x : Fin n → Bool, ‖(strategyGateOp i p ψ).ofLp x‖ ^ 2 =
      2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
    have hlhs : 2 * ∑ x : Fin n → Bool, ‖(strategyGateOp i p ψ).ofLp x‖ ^ 2 =
        ∑ x : Fin n → Bool,
          (‖(strategyGateOp i p ψ).ofLp x‖ ^ 2 +
            ‖(strategyGateOp i p ψ).ofLp (QuantumInformation.bitFlip i x)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, hflip1]
      ring
    have hrhs : 2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 =
        ∑ x : Fin n → Bool,
          (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (QuantumInformation.bitFlip i x)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, hflip]
      ring
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [strategyGateOp_apply, QuantumInformation.bitFlip_same,
      QuantumInformation.bitFlip_bitFlip, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcs : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
    set y := QuantumInformation.bitFlip i x
    cases hxi : x i
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, Complex.neg_re, Complex.neg_im,
        neg_zero, Complex.add_im, Complex.mul_im, add_zero]
      linear_combination
        (((ψ.ofLp x).re ^ 2 + (ψ.ofLp x).im ^ 2) + ((ψ.ofLp y).re ^ 2 + (ψ.ofLp y).im ^ 2)) * hcs
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, Complex.neg_re, Complex.neg_im,
        neg_zero, Complex.add_im, Complex.mul_im, add_zero]
      linear_combination
        (((ψ.ofLp x).re ^ 2 + (ψ.ofLp x).im ^ 2) + ((ψ.ofLp y).re ^ 2 + (ψ.ofLp y).im ^ 2)) * hcs
  linarith

/-- Concrete `4 × 4` two-qubit EWL entanglement matrix `\hat{J}(γ)` in the computational basis
`|00⟩, |01⟩, |10⟩, |11⟩` (`article.tex:155-160`). -/
noncomputable def entangleMat2 (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun
    | 0, 0 => Real.cos (γ / 2)
    | 0, 3 => Complex.I * Real.sin (γ / 2)
    | 1, 1 => Real.cos (γ / 2)
    | 1, 2 => -Complex.I * Real.sin (γ / 2)
    | 2, 1 => -Complex.I * Real.sin (γ / 2)
    | 2, 2 => Real.cos (γ / 2)
    | 3, 0 => Complex.I * Real.sin (γ / 2)
    | 3, 3 => Real.cos (γ / 2)
    | _, _ => 0

/-- Standard lexicographic bijection `Fin 4 ≃ (Fin 2 → Bool)` ordering the 2-qubit basis as
`|00⟩, |01⟩, |10⟩, |11⟩`. -/
def fin4ToBits2 : Fin 4 ≃ (Fin 2 → Bool) where
  toFun
    | 0 => ![false, false]
    | 1 => ![false, true]
    | 2 => ![true, false]
    | 3 => ![true, true]
  invFun a := ⟨(if a 0 then 2 else 0) + (if a 1 then 1 else 0), by cases a 0 <;> cases a 1 <;> simp⟩
  left_inv r := by fin_cases r <;> decide
  right_inv a := by
    ext k
    fin_cases k <;> cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0, h1]

/-- Two-qubit EWL entanglement operator `\hat{J}_{i, j}(γ)` acting on wires `(i, j)` of
`QubitSpace n` (`article.tex:155-160, 234`). -/
noncomputable def entanglePairOp {n : ℕ} (i j : Fin n) (γ : ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    (Real.cos (γ / 2) : ℂ) * ψ.ofLp x +
      Complex.I * (if x i = x j then (1 : ℂ) else -1) * (Real.sin (γ / 2) : ℂ) *
        ψ.ofLp (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x))
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp, grind =]
theorem entanglePairOp_apply {n : ℕ} (i j : Fin n) (γ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (entanglePairOp i j γ ψ).ofLp x =
      (Real.cos (γ / 2) : ℂ) * ψ.ofLp x +
        Complex.I * (if x i = x j then (1 : ℂ) else -1) * (Real.sin (γ / 2) : ℂ) *
          ψ.ofLp (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x)) := by
  rfl

private lemma bitFlip_pair_involutive_apply {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    QuantumInformation.bitFlip j
      (QuantumInformation.bitFlip i
        (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x))) = x := by
  by_cases hij : i = j
  · subst hij; simp
  · ext k
    by_cases h1 : k = j
    · subst h1
      rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ (Ne.symm hij),
        QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ (Ne.symm hij),
        Bool.not_not]
    · by_cases h2 : k = i
      · subst h2
        rw [QuantumInformation.bitFlip_ne _ hij, QuantumInformation.bitFlip_same,
          QuantumInformation.bitFlip_ne _ hij, QuantumInformation.bitFlip_same, Bool.not_not]
      · rw [QuantumInformation.bitFlip_ne _ h1, QuantumInformation.bitFlip_ne _ h2,
          QuantumInformation.bitFlip_ne _ h1, QuantumInformation.bitFlip_ne _ h2]

private lemma bitFlip_pair_same_eq {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) i =
      QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) j) ↔ (x i = x j) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [QuantumInformation.bitFlip_eval, hij, Ne.symm hij]

/-- Action of `entanglePairOp i j γ` on a computational basis ket `ket a` for distinct wires
`i ≠ j`. -/
theorem entanglePairOp_ket {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : ℝ) (a : Fin n → Bool) :
    entanglePairOp i j γ (QuantumInformation.ket a) =
      (Real.cos (γ / 2) : ℂ) • QuantumInformation.ket a +
        (Complex.I * (if a i = a j then (1 : ℂ) else -1) * (Real.sin (γ / 2) : ℂ)) •
          QuantumInformation.ket
            (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i a)) := by
  ext x
  simp only [entanglePairOp_apply, PiLp.add_apply, PiLp.smul_apply, QuantumInformation.ket_apply,
    smul_eq_mul]
  have hflip_eq : QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) = a ↔
      x = QuantumInformation.bitFlip j (QuantumInformation.bitFlip i a) :=
    ⟨fun h ↦ by rw [← h, bitFlip_pair_involutive_apply],
      fun h ↦ by rw [h, bitFlip_pair_involutive_apply]⟩
  by_cases hxa : x = a
  · subst hxa
    have hne : QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) ≠ x := fun h ↦ by
      have hi := congrFun h i
      rw [QuantumInformation.bitFlip_ne _ hij, QuantumInformation.bitFlip_same] at hi
      cases x i <;> simp at hi
    simp [hne, Ne.symm hne]
  · by_cases hxf : x = QuantumInformation.bitFlip j (QuantumInformation.bitFlip i a)
    · subst hxf
      have hsame := bitFlip_pair_same_eq i j a
      simp only [hxa, ↓reduceIte, mul_zero, zero_add, bitFlip_pair_involutive_apply, mul_one]
      by_cases ha : a i = a j
      · rw [if_congr hsame rfl rfl]
      · rw [if_congr hsame rfl rfl]
    · simp [hxa, hxf, hflip_eq.not.mpr hxf]

/-- Exact matrix-entry agreement between `entanglePairOp 0 1 γ` on `QubitSpace 2` and the
`4 × 4` matrix `entangleMat2 γ` from `article.tex:155-160`. -/
theorem inner_ket_entanglePairOp_eq_entangleMat2 (γ : ℝ) (r c : Fin 4) :
    ⟪QuantumInformation.ket (fin4ToBits2 r),
      entanglePairOp 0 1 γ (QuantumInformation.ket (fin4ToBits2 c))⟫_ℂ =
        entangleMat2 γ r c := by
  rw [QuantumInformation.inner_ket_left, entanglePairOp_apply]
  fin_cases r <;> fin_cases c <;>
    simp [fin4ToBits2, QuantumInformation.ket_apply, QuantumInformation.bitFlip_apply,
      entangleMat2, funext_iff, Fin.forall_fin_two]

/-- Unitarity (norm preservation) of `entanglePairOp i j γ` on `QubitSpace n`. -/
@[simp]
theorem norm_entanglePairOp {n : ℕ} (i j : Fin n) (γ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖entanglePairOp i j γ ψ‖ = ‖ψ‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let perm : Equiv.Perm (Fin n → Bool) :=
    (QuantumInformation.bitFlipEquiv i).trans (QuantumInformation.bitFlipEquiv j)
  have hflip1 := Equiv.sum_comp perm (fun x ↦ ‖(entanglePairOp i j γ ψ).ofLp x‖ ^ 2)
  have hflip := Equiv.sum_comp perm fun x ↦ ‖ψ.ofLp x‖ ^ 2
  have hlhs : 2 * ∑ x : Fin n → Bool, ‖(entanglePairOp i j γ ψ).ofLp x‖ ^ 2 =
      ∑ x : Fin n → Bool,
        (‖(entanglePairOp i j γ ψ).ofLp x‖ ^ 2 +
          ‖(entanglePairOp i j γ ψ).ofLp (perm x)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, hflip1]
    ring
  have hrhs : 2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 =
      ∑ x : Fin n → Bool, (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (perm x)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, hflip]
    ring
  have hdouble : 2 * ∑ x : Fin n → Bool, ‖(entanglePairOp i j γ ψ).ofLp x‖ ^ 2 =
      2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hperm_x : perm x = QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) := by
      simp [perm]
    rw [hperm_x, entanglePairOp_apply, entanglePairOp_apply,
      bitFlip_pair_involutive_apply i j x]
    have hsame := bitFlip_pair_same_eq i j x
    have hcs : Real.cos (γ / 2) ^ 2 + Real.sin (γ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (γ / 2)
    set y := QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x)
    by_cases hxy : x i = x j
    · simp only [hxy, hsame.mpr hxy, ↓reduceIte, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.add_im,
        Complex.mul_im, add_zero, zero_add, Complex.one_re, Complex.one_im]
      linear_combination
        (((ψ.ofLp x).re ^ 2 + (ψ.ofLp x).im ^ 2) + ((ψ.ofLp y).re ^ 2 + (ψ.ofLp y).im ^ 2)) * hcs
    · simp only [hxy, mt hsame.mp hxy, ↓reduceIte, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, neg_zero, Complex.add_im, Complex.mul_im,
        add_zero, zero_add]
      linear_combination
        (((ψ.ofLp x).re ^ 2 + (ψ.ofLp x).im ^ 2) + ((ψ.ofLp y).re ^ 2 + (ψ.ofLp y).im ^ 2)) * hcs
  linarith

/-- Two-wire `SWAP(i, j)` operator on `QubitSpace n`, permuting wires `i` and `j`
(`article.tex:237`). -/
def swapWireOp {n : ℕ} (i j : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ Equiv.swap i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem swapWireOp_apply {n : ℕ} (i j : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (swapWireOp i j ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap i j) := by
  rfl

@[simp]
theorem swapWireOp_swapWireOp {n : ℕ} (i j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    swapWireOp i j (swapWireOp i j ψ) = ψ := by
  ext x
  simp only [swapWireOp_apply]
  have hcomp : (x ∘ Equiv.swap i j) ∘ Equiv.swap i j = x := by
    ext k
    simp
  rw [hcomp]

/-- Action of `swapWireOp i j` on a computational basis ket `ket a`. -/
@[simp]
theorem swapWireOp_ket {n : ℕ} (i j : Fin n) (a : Fin n → Bool) :
    swapWireOp i j (QuantumInformation.ket a) = QuantumInformation.ket (a ∘ Equiv.swap i j) := by
  ext x
  simp only [swapWireOp_apply, QuantumInformation.ket_apply]
  have heq : (x ∘ Equiv.swap i j = a) ↔ (x = a ∘ Equiv.swap i j) :=
    ⟨fun h ↦ by ext k; simpa using congrFun h (Equiv.swap i j k),
      fun h ↦ by ext k; simpa using congrFun h (Equiv.swap i j k)⟩
  simp [heq]

/-- Unitarity (norm preservation) of `swapWireOp i j` on `QubitSpace n`. -/
@[simp]
theorem norm_swapWireOp {n : ℕ} (i j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    ‖swapWireOp i j ψ‖ = ‖ψ‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let e : Equiv.Perm (Fin n → Bool) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)
  exact Equiv.sum_comp e fun x ↦ ‖ψ.ofLp x‖ ^ 2

/-- Single-qubit Hadamard operator `H_i` acting on wire `i : Fin n` of `QubitSpace n`
(`article.tex:248-250`). -/
noncomputable def hadamardWireOp {n : ℕ} (i : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ((Real.sqrt 2)⁻¹ : ℂ) *
      (ψ.ofLp (QuantumInformation.bitFlip i x) +
        (if x i then (-1 : ℂ) else 1) * ψ.ofLp x)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp, grind =]
theorem hadamardWireOp_apply {n : ℕ} (i : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (hadamardWireOp i ψ).ofLp x =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        (ψ.ofLp (QuantumInformation.bitFlip i x) +
          (if x i then (-1 : ℂ) else 1) * ψ.ofLp x) := by
  rfl

/-- Action of `hadamardWireOp i` on a computational basis ket `ket a`. -/
theorem hadamardWireOp_ket {n : ℕ} (i : Fin n) (a : Fin n → Bool) :
    hadamardWireOp i (QuantumInformation.ket a) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (QuantumInformation.ket (QuantumInformation.bitFlip i a) +
          (if a i then (-1 : ℂ) else 1) • QuantumInformation.ket a) := by
  ext x
  simp only [hadamardWireOp_apply, PiLp.smul_apply, PiLp.add_apply, QuantumInformation.ket_apply,
    smul_eq_mul]
  have hflip_eq : QuantumInformation.bitFlip i x = a ↔ x = QuantumInformation.bitFlip i a :=
    ⟨fun h ↦ by rw [← h, QuantumInformation.bitFlip_bitFlip],
      fun h ↦ by rw [h, QuantumInformation.bitFlip_bitFlip]⟩
  by_cases hxa : x = a
  · subst hxa
    have hne : QuantumInformation.bitFlip i x ≠ x := fun h ↦ by
      have hi := congrFun h i
      rw [QuantumInformation.bitFlip_same] at hi
      cases x i <;> simp at hi
    simp [hne, Ne.symm hne]
  · by_cases hxf : x = QuantumInformation.bitFlip i a
    · subst hxf
      simp [hxa]
    · simp [hxa, hxf, hflip_eq.not.mpr hxf]

/-- Unitarity (norm preservation) of `hadamardWireOp i` on `QubitSpace n`. -/
@[simp]
theorem norm_hadamardWireOp {n : ℕ} (i : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    ‖hadamardWireOp i ψ‖ = ‖ψ‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hflip1 := Equiv.sum_comp (QuantumInformation.bitFlipEquiv i)
    (fun x ↦ ‖(hadamardWireOp i ψ).ofLp x‖ ^ 2)
  simp only [QuantumInformation.bitFlipEquiv_apply] at hflip1
  have hflip2 := Equiv.sum_comp (QuantumInformation.bitFlipEquiv i) (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
  simp only [QuantumInformation.bitFlipEquiv_apply] at hflip2
  have hlhs : 2 * ∑ x : Fin n → Bool, ‖(hadamardWireOp i ψ).ofLp x‖ ^ 2 =
      ∑ x : Fin n → Bool,
        (‖(hadamardWireOp i ψ).ofLp x‖ ^ 2 +
          ‖(hadamardWireOp i ψ).ofLp (QuantumInformation.bitFlip i x)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, hflip1]
    ring
  have hrhs : 2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 =
      ∑ x : Fin n → Bool,
        (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (QuantumInformation.bitFlip i x)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, hflip2]
    ring
  have hdouble : 2 * ∑ x : Fin n → Bool, ‖(hadamardWireOp i ψ).ofLp x‖ ^ 2 =
      2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hadamardWireOp_apply, QuantumInformation.bitFlip_same,
      QuantumInformation.bitFlip_bitFlip, ← Complex.normSq_eq_norm_sq, map_mul, map_inv₀]
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.normSq_apply]
    cases x i <;> simp <;> ring
  linarith

/-- Two-wire controlled-NOT gate `CNOT(ctrl, targ)` on `QubitSpace n` (`article.tex:252-257`). -/
def cnotWireOp {n : ℕ} (ctrl targ : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ψ.ofLp (if x ctrl then QuantumInformation.bitFlip targ x else x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem cnotWireOp_apply {n : ℕ} (ctrl targ : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (cnotWireOp ctrl targ ψ).ofLp x =
      ψ.ofLp (if x ctrl then QuantumInformation.bitFlip targ x else x) := by
  rfl

private lemma cnot_bits_involutive {n : ℕ} {ctrl targ : Fin n} (h : ctrl ≠ targ) :
    Function.Involutive (fun x : Fin n → Bool ↦
      if x ctrl then QuantumInformation.bitFlip targ x else x) := by
  intro x
  by_cases hx : x ctrl = true
  · have hctrl : QuantumInformation.bitFlip targ x ctrl = true := by
      rw [QuantumInformation.bitFlip_ne _ h, hx]
    simp [hx, hctrl]
  · simp [hx]

/-- Action of `cnotWireOp ctrl targ` on a computational basis ket `ket a` when `ctrl ≠ targ`. -/
@[simp]
theorem cnotWireOp_ket {n : ℕ} {ctrl targ : Fin n} (h : ctrl ≠ targ) (a : Fin n → Bool) :
    cnotWireOp ctrl targ (QuantumInformation.ket a) =
      QuantumInformation.ket (if a ctrl then QuantumInformation.bitFlip targ a else a) := by
  ext x
  simp only [cnotWireOp_apply, QuantumInformation.ket_apply]
  let f : (Fin n → Bool) → (Fin n → Bool) :=
    fun y ↦ if y ctrl then QuantumInformation.bitFlip targ y else y
  have hinv : Function.Involutive f := cnot_bits_involutive h
  have heq : f x = a ↔ x = f a :=
    ⟨fun ha ↦ by rw [← ha, hinv x], fun hx ↦ by rw [hx, hinv a]⟩
  exact if_congr heq rfl rfl

/-- Unitarity (norm preservation) of `cnotWireOp ctrl targ` when `ctrl ≠ targ`. -/
theorem norm_cnotWireOp {n : ℕ} {ctrl targ : Fin n} (h : ctrl ≠ targ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖cnotWireOp ctrl targ ψ‖ = ‖ψ‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp (cnot_bits_involutive h).toPerm fun x ↦ ‖ψ.ofLp x‖ ^ 2

/-- GHZ state generation identity (`article.tex:258`): applying `H_0`, `CNOT(0, 1)`, and
`CNOT(1, 2)` to `|000⟩` produces `(|000⟩ + |111⟩) / √2`. -/
theorem ghz_three_ket :
    cnotWireOp 1 2 (cnotWireOp 0 1
      (hadamardWireOp 0 (QuantumInformation.ket (fun _ : Fin 3 ↦ false)))) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (QuantumInformation.ket (fun _ : Fin 3 ↦ false) +
          QuantumInformation.ket (fun _ : Fin 3 ↦ true)) := by
  rw [hadamardWireOp_ket]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add,
    cnotWireOp_ket (by decide : (0 : Fin 3) ≠ 1),
    cnotWireOp_ket (by decide : (1 : Fin 3) ≠ 2)]
  have hf0 : QuantumInformation.bitFlip (0 : Fin 3) (fun _ : Fin 3 ↦ false) 0 = true := by decide
  have hf1 : QuantumInformation.bitFlip (1 : Fin 3)
      (QuantumInformation.bitFlip (0 : Fin 3) (fun _ : Fin 3 ↦ false)) 1 = true := by decide
  have hall : QuantumInformation.bitFlip (2 : Fin 3)
      (QuantumInformation.bitFlip (1 : Fin 3)
        (QuantumInformation.bitFlip (0 : Fin 3) (fun _ : Fin 3 ↦ false))) =
      (fun _ : Fin 3 ↦ true) := by
    ext k; fin_cases k <;> decide
  simp only [hf0, ↓reduceIte, hf1, hall]
  exact congrArg _ (add_comm _ _)

end Papers.arxiv_2310_18067
