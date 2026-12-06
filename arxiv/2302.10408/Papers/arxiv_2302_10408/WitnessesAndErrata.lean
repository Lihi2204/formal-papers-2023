module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashutosh Shukla, Erhan Kutanoglu, John J.
   Hasenbein, "Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding
   Events", arXiv:2302.10408v1, https://arxiv.org/abs/2302.10408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10408.BudgetAndParametric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness and Source Discrepancy Counterexamples

Concrete finite-network verification and source-discrepancy disproofs for `arXiv:2302.10408v1`:

1. **Joint non-vacuity witness (`joint_strict_witness`)**: a 3-substation, 3-bus, 2-branch,
   3-scenario valid power grid satisfying `IsValidGrid`, `HasPositiveHardeningCost`, strictly
   positive probability weights `IsProbWeights`, and strict separation across all bounds:
   `0 < wsOptVal < soOptVal < gridEevVal < roOptVal`, `0 < gridEvpi`, and `0 < gridVss`.
2. **Note 1 (`erratum_angle_bigM_not_minimal`, `model.tex:219`)**: a valid 2-bus, 1-branch grid
   where `2 * π * B_r < F_r + 2 * π * B_r` already enforces exact DC power flow equivalence.
3. **Note 2 (`erratum_eq_equal_load_shed_requires_pos_prob`, `model.tex:251`;
   `erratum_zero_shed_budget_requires_pos_prob`, `results.tex:12`)**: valid 1-substation,
   2-scenario grids with a zero-weight scenario `p 1 = 0` showing that `soObjective = roObjective`
   can hold without equal scenario load sheds and `soOptVal = 0` can hold when `roOptVal ≠ 0`.
4. **Note 3 (`erratum_ev_fractional_mean_bigM_infeasible`, `results.tex:57`)**: a valid
   1-substation, 2-scenario grid with fractional mean flood height `meanFloodScenario = 1/4` where
   the big-M linking constraints are infeasible for every `mLink1, mLink2, busOp`, while exact
   indicator recourse (`exactBusOp`) remains feasible.
5. **Note 4 (`erratum_opti_budget_discrete_omega`, `results.tex:116`)**: a valid 1-substation,
   2-scenario grid where intermediate budget `1 ∈ (0, minZeroShedBudget)` is never optimal for
   any `ω ≥ 0` (violating existence) and interior realized budget `3 ∈ (0, minZeroShedBudget)` is
   optimal for all `ω ∈ [4, 6]` (violating uniqueness).

## Main declarations

- `Papers.arxiv_2302_10408.witnessGrid`, `Papers.arxiv_2302_10408.witnessΔ`,
  `Papers.arxiv_2302_10408.witnessProb`
- `Papers.arxiv_2302_10408.joint_strict_witness`
- `Papers.arxiv_2302_10408.erratum_angle_bigM_not_minimal`
- `Papers.arxiv_2302_10408.erratum_eq_equal_load_shed_requires_pos_prob`
- `Papers.arxiv_2302_10408.erratum_zero_shed_budget_requires_pos_prob`
- `Papers.arxiv_2302_10408.erratum_ev_fractional_mean_bigM_infeasible`
- `Papers.arxiv_2302_10408.erratum_opti_budget_discrete_omega`

## Source correspondence

Corresponds to `model.tex` (lines 219, 251) and `results.tex`
(lines 12, 53--65, 116), and verifies non-vacuity of the main theorems across the paper.

## Formalization Notes

Documents and disproves the edge-case assertions cataloged in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization

section JointStrictWitness

/-- Concrete 3-substation, 3-bus, 2-branch valid power grid for non-vacuity witnessing. -/
def witnessGrid : SubstationGrid (Fin 3) (Fin 3) (Fin 2) where
  substation := id
  fromBus := ![0, 1]
  toBus := ![2, 2]
  slackBus := 0
  susceptance := fun _ ↦ 1
  thermalLimit := fun _ ↦ 10
  load := ![5, 3, 1]
  genMin := fun _ ↦ 0
  genMax := ![10, 10, 0]
  fixedCost := fun _ ↦ 1
  varCost := fun _ ↦ 1
  maxHardening := fun _ ↦ 5

/-- Three-scenario flood matrix on `witnessGrid`:
substation `0` sees heights `(2, 3, 0)`, substation `1` sees `(2, 2, 2)`, and substation `2`
remains dry `(0, 0, 0)`. -/
def witnessΔ : Fin 3 → Fin 3 → ℕ :=
  ![![2, 3, 0], ![2, 2, 2], ![0, 0, 0]]

/-- Strictly positive probability weights `(1/2, 1/6, 1/3)` on `Fin 3`. -/
noncomputable def witnessProb : Fin 3 → ℝ := ![1 / 2, 1 / 6, 1 / 3]

/-- Unique MVP-optimal plan at `budget = 3`: harden substation `0` to height `2`. -/
def witnessBarPlan : HardeningPlan (Fin 3) where
  choose := ![1, 0, 0]
  height := ![2, 0, 0]

/-- Optimal SO plan at `budget = 3`: harden substation `1` to height `2`. -/
def witnessSOPlan : HardeningPlan (Fin 3) where
  choose := ![0, 1, 0]
  height := ![0, 2, 0]

theorem witnessGrid_isValidGrid : IsValidGrid witnessGrid := by
  refine isValidGrid_iff.mpr ⟨fun j ↦ ?_, fun _ ↦ by norm_num [witnessGrid],
    fun _ ↦ by norm_num [witnessGrid], fun j ↦ ?_, fun _ ↦ by norm_num [witnessGrid]⟩
  · fin_cases j <;> norm_num [witnessGrid]
  · fin_cases j <;> norm_num [witnessGrid]

theorem witnessProb_isProbWeights : IsProbWeights witnessProb := by
  refine isProbWeights_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k <;> norm_num [witnessProb]
  · rw [Fin.sum_univ_three]; norm_num [witnessProb]

theorem witnessProb_pos (k : Fin 3) : 0 < witnessProb k := by
  fin_cases k <;> norm_num [witnessProb]

theorem witnessGrid_hasPositiveHardeningCost :
    HasPositiveHardeningCost witnessGrid witnessΔ := by
  rw [hasPositiveHardeningCost_iff]
  intro i _
  exact Or.inl (by norm_num [witnessGrid])

private lemma witness_exactBusOp_two {x : Fin 3 → ℕ} {δ : Fin 3 → ℝ} (hδ2 : δ 2 ≤ (x 2 : ℝ)) :
    exactBusOp witnessGrid δ x 2 = 1 :=
  exactBusOp_eq_one_of_le (G := witnessGrid) (δ := δ) (x := x) (j := 2) hδ2

private noncomputable def intDispatch (z s g u a : Fin 3 → ℤ) (e : Fin 2 → ℤ) :
    PowerFlowDispatch (Fin 3) (Fin 2) where
  busOp j := (z j : ℝ)
  loadServed j := (s j : ℝ)
  genPower j := (g j : ℝ)
  genCommit j := (u j : ℝ)
  angle j := (a j : ℝ)
  branchFlow r := (e r : ℝ)

private lemma witness_exact_of_int {z s g u a : Fin 3 → ℤ} {e : Fin 2 → ℤ}
    (hCheck : (∀ j : Fin 3, z j = 0 ∨ z j = 1) ∧
      (∀ j : Fin 3, u j = 0 ∨ u j = 1) ∧
      (∀ j : Fin 3, 0 ≤ s j) ∧
      (∀ j : Fin 3, 0 ≤ g j) ∧
      (∀ j : Fin 3, u j ≤ z j) ∧
      (∀ j : Fin 3, g j ≤ u j * (![10, 10, 0] j : ℤ)) ∧
      (∀ r : Fin 2, -(z (![0, 1] r) * 10) ≤ e r ∧ e r ≤ z (![0, 1] r) * 10) ∧
      (∀ r : Fin 2, -(z (![2, 2] r) * 10) ≤ e r ∧ e r ≤ z (![2, 2] r) * 10) ∧
      (∀ j : Fin 3,
        (∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 3) r = j), e r) -
          (∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ (![2, 2] : Fin 2 → Fin 3) r = j), e r) =
            g j - s j) ∧
      (∀ j : Fin 3, -2 ≤ a j ∧ a j ≤ 2) ∧
      a 0 = 0 ∧
      (∀ j : Fin 3, s j ≤ z j * (![5, 3, 1] j : ℤ)) ∧
      (∀ r : Fin 2, z (![0, 1] r) = 1 → z (![2, 2] r) = 1 →
        a (![0, 1] r) - a (![2, 2] r) = e r)) :
    IsExactDispatchFeasible witnessGrid (intDispatch z s g u a e) := by
  rcases hCheck with ⟨hz, hu, hs0, hg0, huz, hMax, heF, heT, hBal, hAng, hSlack, hLoad, hOhm⟩
  refine isExactDispatchFeasible_iff.mpr ⟨isBaseDispatchFeasible_iff.mpr
    ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun r ↦ ?_, fun r ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩, fun j ↦ ?_, fun r hf ht ↦ ?_⟩
  · rcases hz j with h0 | h1
    · exact Or.inl (by simp [intDispatch, h0])
    · exact Or.inr (by simp [intDispatch, h1])
  · rcases hu j with h0 | h1
    · exact Or.inl (by simp [intDispatch, h0])
    · exact Or.inr (by simp [intDispatch, h1])
  · dsimp only [intDispatch]; exact_mod_cast hs0 j
  · dsimp only [intDispatch]; exact_mod_cast hg0 j
  · dsimp only [intDispatch]; exact_mod_cast huz j
  · constructor
    · dsimp only [intDispatch, witnessGrid]; rw [mul_zero]; exact_mod_cast hg0 j
    · have hm : witnessGrid.genMax j = ((![10, 10, 0] j : ℤ) : ℝ) := by
        fin_cases j <;> norm_num [witnessGrid]
      dsimp only [intDispatch]; rw [hm]; exact_mod_cast hMax j
  · dsimp only [intDispatch, witnessGrid]
    exact ⟨by exact_mod_cast (heF r).1, by exact_mod_cast (heF r).2⟩
  · dsimp only [intDispatch, witnessGrid]
    exact ⟨by exact_mod_cast (heT r).1, by exact_mod_cast (heT r).2⟩
  · dsimp only [intDispatch, witnessGrid]
    rw [← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sub, ← Int.cast_sub]
    exact_mod_cast hBal j
  · have hLo : (-2 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast (hAng j).1
    have hHi : (a j : ℝ) ≤ (2 : ℝ) := by exact_mod_cast (hAng j).2
    dsimp only [intDispatch]
    constructor <;> linarith [Real.two_le_pi]
  · dsimp only [intDispatch, witnessGrid]; exact_mod_cast hSlack
  · have hl : witnessGrid.load j = ((![5, 3, 1] j : ℤ) : ℝ) := by
      fin_cases j <;> norm_num [witnessGrid]
    dsimp only [intDispatch]; rw [hl]; exact_mod_cast hLoad j
  · dsimp only [intDispatch, witnessGrid] at hf ht ⊢
    have hf' : z (![0, 1] r) = 1 := Int.cast_eq_one.mp hf
    have ht' : z (![2, 2] r) = 1 := Int.cast_eq_one.mp ht
    rw [one_mul, ← Int.cast_sub]
    exact_mod_cast hOhm r hf' ht'

private lemma witness_dispatch_11 (x : Fin 3 → ℕ) (δ : Fin 3 → ℝ)
    (h0 : δ 0 ≤ (x 0 : ℝ)) (h1 : δ 1 ≤ (x 1 : ℝ)) (h2 : δ 2 ≤ (x 2 : ℝ)) :
    IsIndicatorRecourseFeasible witnessGrid x δ
      (intDispatch ![1, 1, 1] ![5, 3, 1] ![6, 3, 0] ![1, 1, 0] ![0, -1, -1] ![1, 0]) := by
  refine isIndicatorRecourseFeasible_iff.mpr ⟨fun j ↦ ?_, witness_exact_of_int (by decide)⟩
  fin_cases j
  · simpa [intDispatch] using (exactBusOp_eq_one_of_le (G := witnessGrid) (j := 0) h0).symm
  · simpa [intDispatch] using (exactBusOp_eq_one_of_le (G := witnessGrid) (j := 1) h1).symm
  · simpa [intDispatch] using (witness_exactBusOp_two h2).symm

private lemma witness_dispatch_10 (x : Fin 3 → ℕ) (δ : Fin 3 → ℝ)
    (h0 : δ 0 ≤ (x 0 : ℝ)) (h1 : (x 1 : ℝ) < δ 1) (h2 : δ 2 ≤ (x 2 : ℝ)) :
    IsIndicatorRecourseFeasible witnessGrid x δ
      (intDispatch ![1, 0, 1] ![5, 0, 1] ![6, 0, 0] ![1, 0, 0] ![0, 0, -1] ![1, 0]) := by
  refine isIndicatorRecourseFeasible_iff.mpr ⟨fun j ↦ ?_, witness_exact_of_int (by decide)⟩
  fin_cases j
  · simpa [intDispatch] using (exactBusOp_eq_one_of_le (G := witnessGrid) (j := 0) h0).symm
  · simpa [intDispatch] using (exactBusOp_eq_zero_of_lt (G := witnessGrid) (j := 1) h1).symm
  · simpa [intDispatch] using (witness_exactBusOp_two h2).symm

private lemma witness_dispatch_01 (x : Fin 3 → ℕ) (δ : Fin 3 → ℝ)
    (h0 : (x 0 : ℝ) < δ 0) (h1 : δ 1 ≤ (x 1 : ℝ)) (h2 : δ 2 ≤ (x 2 : ℝ)) :
    IsIndicatorRecourseFeasible witnessGrid x δ
      (intDispatch ![0, 1, 1] ![0, 3, 1] ![0, 4, 0] ![0, 1, 0] ![0, 1, 0] ![0, 1]) := by
  refine isIndicatorRecourseFeasible_iff.mpr ⟨fun j ↦ ?_, witness_exact_of_int (by decide)⟩
  fin_cases j
  · simpa [intDispatch] using (exactBusOp_eq_zero_of_lt (G := witnessGrid) (j := 0) h0).symm
  · simpa [intDispatch] using (exactBusOp_eq_one_of_le (G := witnessGrid) (j := 1) h1).symm
  · simpa [intDispatch] using (witness_exactBusOp_two h2).symm

private lemma witnessRecourse_eq (x : Fin 3 → ℕ) (δ : Fin 3 → ℝ) (h2 : δ 2 ≤ (x 2 : ℝ)) :
    recourseIndicatorVal witnessGrid x δ =
      if δ 0 ≤ (x 0 : ℝ) then (if δ 1 ≤ (x 1 : ℝ) then 0 else 3)
      else (if δ 1 ≤ (x 1 : ℝ) then 5 else 9) := by
  have hBdd := bddBelow_totalLoadShed_indicator witnessGrid_isValidGrid x δ
  by_cases h0 : δ 0 ≤ (x 0 : ℝ) <;> by_cases h1 : δ 1 ≤ (x 1 : ℝ)
  · simp only [h0, h1, ↓reduceIte]
    refine le_antisymm ?_ (recourseIndicatorVal_nonneg witnessGrid_isValidGrid x δ)
    have hLe := csInf_le hBdd ⟨_, witness_dispatch_11 x δ h0 h1 h2, rfl⟩
    have hVal : totalLoadShed witnessGrid
        (intDispatch ![1, 1, 1] ![5, 3, 1] ![6, 3, 0] ![1, 1, 0] ![0, -1, -1] ![1, 0]) = 0 := by
      rw [totalLoadShed_def, Fin.sum_univ_three]; norm_num [witnessGrid, intDispatch]
    rw [recourseIndicatorVal_def]
    exact hLe.trans_eq hVal
  · have h1' : (x 1 : ℝ) < δ 1 := not_le.mp h1
    simp only [h0, h1, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hLe := csInf_le hBdd ⟨_, witness_dispatch_10 x δ h0 h1' h2, rfl⟩
      have hVal : totalLoadShed witnessGrid
          (intDispatch ![1, 0, 1] ![5, 0, 1] ![6, 0, 0] ![1, 0, 0] ![0, 0, -1] ![1, 0]) = 3 := by
        rw [totalLoadShed_def, Fin.sum_univ_three]; norm_num [witnessGrid, intDispatch]
      rw [recourseIndicatorVal_def]
      exact hLe.trans_eq hVal
    · rw [recourseIndicatorVal_def]
      refine le_csInf ⟨_, ⟨_, witness_dispatch_10 x δ h0 h1' h2, rfl⟩⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hd
      obtain ⟨hdBase, hdLoad, _⟩ := isExactDispatchFeasible_iff.mp hdExact
      have hOp1 : d.busOp 1 = 0 :=
        (hdOp 1).trans (exactBusOp_eq_zero_of_lt (G := witnessGrid) (δ := δ) (x := x) h1')
      have hs1 : d.loadServed 1 = 0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hOp1
      have hBin := (isBaseDispatchFeasible_iff.mp hdBase).1
      have h0b : d.busOp 0 ≤ 1 := by rcases hBin 0 with hb | hb <;> linarith
      have h2b : d.busOp 2 ≤ 1 := by rcases hBin 2 with hb | hb <;> linarith
      have hs0 : d.loadServed 0 ≤ 5 :=
        (hdLoad 0).trans (by norm_num [witnessGrid]; linarith)
      have hs2 : d.loadServed 2 ≤ 1 :=
        (hdLoad 2).trans (by norm_num [witnessGrid]; linarith)
      rw [totalLoadShed_def, Fin.sum_univ_three]
      norm_num [witnessGrid] at hs0 hs2 ⊢
      linarith
  · have h0' : (x 0 : ℝ) < δ 0 := not_le.mp h0
    simp only [h0, h1, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hLe := csInf_le hBdd ⟨_, witness_dispatch_01 x δ h0' h1 h2, rfl⟩
      have hVal : totalLoadShed witnessGrid
          (intDispatch ![0, 1, 1] ![0, 3, 1] ![0, 4, 0] ![0, 1, 0] ![0, 1, 0] ![0, 1]) = 5 := by
        rw [totalLoadShed_def, Fin.sum_univ_three]; norm_num [witnessGrid, intDispatch]
      rw [recourseIndicatorVal_def]
      exact hLe.trans_eq hVal
    · rw [recourseIndicatorVal_def]
      refine le_csInf ⟨_, ⟨_, witness_dispatch_01 x δ h0' h1 h2, rfl⟩⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hd
      obtain ⟨hdBase, hdLoad, _⟩ := isExactDispatchFeasible_iff.mp hdExact
      have hOp0 : d.busOp 0 = 0 :=
        (hdOp 0).trans (exactBusOp_eq_zero_of_lt (G := witnessGrid) (δ := δ) (x := x) h0')
      have hs0 : d.loadServed 0 = 0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hOp0
      have hBin := (isBaseDispatchFeasible_iff.mp hdBase).1
      have h1b : d.busOp 1 ≤ 1 := by rcases hBin 1 with hb | hb <;> linarith
      have h2b : d.busOp 2 ≤ 1 := by rcases hBin 2 with hb | hb <;> linarith
      have hs1 : d.loadServed 1 ≤ 3 :=
        (hdLoad 1).trans (by norm_num [witnessGrid]; linarith)
      have hs2 : d.loadServed 2 ≤ 1 :=
        (hdLoad 2).trans (by norm_num [witnessGrid]; linarith)
      rw [totalLoadShed_def, Fin.sum_univ_three]
      norm_num [witnessGrid] at hs1 hs2 ⊢
      linarith
  · have h0' : (x 0 : ℝ) < δ 0 := not_le.mp h0
    have h1' : (x 1 : ℝ) < δ 1 := not_le.mp h1
    simp only [h0, h1, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · calc recourseIndicatorVal witnessGrid x δ ≤ ∑ j : Fin 3, witnessGrid.load j :=
          recourseIndicatorVal_le_sum_load witnessGrid_isValidGrid x δ
        _ = 9 := by rw [Fin.sum_univ_three]; norm_num [witnessGrid]
    · rw [recourseIndicatorVal_def]
      refine le_csInf ⟨_, ⟨zeroFlowDispatch (exactBusOp witnessGrid δ x),
        zeroFlowDispatch_isIndicatorRecourseFeasible witnessGrid_isValidGrid x δ, rfl⟩⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hd
      obtain ⟨hdBase, _, _⟩ := isExactDispatchFeasible_iff.mp hdExact
      obtain ⟨_, _, _, hg0, _, hGen, hFrom, _, hBal, _, _⟩ :=
        isBaseDispatchFeasible_iff.mp hdBase
      have hOp0 : d.busOp 0 = 0 :=
        (hdOp 0).trans (exactBusOp_eq_zero_of_lt (G := witnessGrid) (δ := δ) (x := x) h0')
      have hOp1 : d.busOp 1 = 0 :=
        (hdOp 1).trans (exactBusOp_eq_zero_of_lt (G := witnessGrid) (δ := δ) (x := x) h1')
      have hs0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hOp0
      have hs1 := loadServed_eq_zero_of_busOp_eq_zero hdBase hOp1
      have hg2 : d.genPower 2 = 0 := by
        have hLo := hg0 2
        have hHi := (hGen 2).2
        simp [witnessGrid] at hHi
        linarith
      have he0 : d.branchFlow 0 = 0 := by
        have hf := hFrom 0
        simp [witnessGrid, hOp0] at hf
        linarith
      have he1 : d.branchFlow 1 = 0 := by
        have hf := hFrom 1
        simp [witnessGrid, hOp1] at hf
        linarith
      have hb2 := hBal 2
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two] at hb2
      norm_num [witnessGrid, he0, he1, hg2] at hb2
      have hs2 : d.loadServed 2 = 0 := by linarith
      rw [totalLoadShed_def, Fin.sum_univ_three, hs0, hs1, hs2]
      norm_num [witnessGrid]

private lemma witness_feasible_bounds {plan : HardeningPlan (Fin 3)}
    (hp : plan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3) :
    plan.height 0 ≤ 2 ∧ plan.height 1 ≤ 2 ∧ plan.height 2 = 0 ∧
      ¬ (0 < plan.height 0 ∧ 0 < plan.height 1) := by
  obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hp)
  have hi0 : (0 : Fin 3) ∈ floodedSubstations witnessΔ :=
    mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩
  have hi1 : (1 : Fin 3) ∈ floodedSubstations witnessΔ :=
    mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩
  have hi2 : (2 : Fin 3) ∉ floodedSubstations witnessΔ := by
    intro h
    obtain ⟨k, hk⟩ := mem_floodedSubstations_iff.mp h
    fin_cases k <;> norm_num [witnessΔ] at hk
  have hcSum : hardeningCost witnessGrid witnessΔ plan =
      ∑ i : Fin 3, (1 * plan.choose i + 1 * (plan.height i : ℝ)) := by
    rw [hardeningCost_def]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiMem ↦ ?_
    have hNot : i ∉ floodedSubstations witnessΔ := fun h ↦
      hiMem (mem_floodedSubstationFinset_iff.mpr h)
    obtain ⟨hy0, hx0⟩ := (isUnbudgetedHardening_iff.mp hUnbud).1 i hNot
    simp [hy0, hx0]
  have hCost3 : (plan.choose 0 + (plan.height 0 : ℝ)) +
      (plan.choose 1 + (plan.height 1 : ℝ)) ≤ 3 := by
    rw [hcSum, Fin.sum_univ_three] at hCost
    obtain ⟨hy2, hx2⟩ := (isUnbudgetedHardening_iff.mp hUnbud).1 2 hi2
    rw [hy2, hx2] at hCost
    linarith
  have hNonneg0 : 0 ≤ plan.choose 0 + (plan.height 0 : ℝ) := by
    obtain ⟨hBin0, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 0 hi0
    rcases hBin0 with h0 | h1 <;> linarith [show (0 : ℝ) ≤ plan.height 0 from Nat.cast_nonneg _]
  have hNonneg1 : 0 ≤ plan.choose 1 + (plan.height 1 : ℝ) := by
    obtain ⟨hBin1, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 1 hi1
    rcases hBin1 with h0 | h1 <;> linarith [show (0 : ℝ) ≤ plan.height 1 from Nat.cast_nonneg _]
  have hx0Le : plan.height 0 ≤ 2 := by
    by_contra hGt
    have hx3 : 3 ≤ plan.height 0 := Nat.lt_of_not_ge hGt
    obtain ⟨hBin0, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 0 hi0
    rcases hBin0 with hy0 | hy1
    · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
    · have : (3 : ℝ) ≤ plan.height 0 := by exact_mod_cast hx3
      linarith
  have hx1Le : plan.height 1 ≤ 2 := by
    by_contra hGt
    have hx3 : 3 ≤ plan.height 1 := Nat.lt_of_not_ge hGt
    obtain ⟨hBin1, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 1 hi1
    rcases hBin1 with hy0 | hy1
    · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
    · have : (3 : ℝ) ≤ plan.height 1 := by exact_mod_cast hx3
      linarith
  have hx2Zero : plan.height 2 = 0 := ((isUnbudgetedHardening_iff.mp hUnbud).1 2 hi2).2
  have hNotBoth : ¬ (0 < plan.height 0 ∧ 0 < plan.height 1) := by
    rintro ⟨hp0, hp1⟩
    obtain ⟨hBin0, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 0 hi0
    obtain ⟨hBin1, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 1 hi1
    have hc0 : plan.choose 0 = 1 := by
      rcases hBin0 with hy0 | hy1
      · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
      · exact hy1
    have hc1 : plan.choose 1 = 1 := by
      rcases hBin1 with hy0 | hy1
      · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
      · exact hy1
    have hp0R : (1 : ℝ) ≤ plan.height 0 := by exact_mod_cast hp0
    have hp1R : (1 : ℝ) ≤ plan.height 1 := by exact_mod_cast hp1
    linarith
  exact ⟨hx0Le, hx1Le, hx2Zero, hNotBoth⟩

private lemma witnessBarPlan_mem :
    witnessBarPlan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3 := by
  refine mem_firstStageFeasibleSet_iff.mpr (isFirstStageFeasible_iff.mpr ⟨?_, ?_⟩)
  · refine isUnbudgetedHardening_iff.mpr ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases i
      · exfalso; exact hi (mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩)
      · exfalso; exact hi (mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩)
      · simp [witnessBarPlan]
    · fin_cases i <;> [exact ⟨Or.inr rfl, by norm_num [witnessBarPlan, witnessGrid]⟩;
        exact ⟨Or.inl rfl, by norm_num [witnessBarPlan, witnessGrid]⟩;
        exact ⟨Or.inl rfl, by norm_num [witnessBarPlan, witnessGrid]⟩]
  · rw [hardeningCost_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_).trans ?_
    · intro i _ _; fin_cases i <;> norm_num [witnessGrid, witnessBarPlan]
    · rw [Fin.sum_univ_three]; norm_num [witnessGrid, witnessBarPlan]

private lemma witnessSOPlan_mem : witnessSOPlan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3 := by
  refine mem_firstStageFeasibleSet_iff.mpr (isFirstStageFeasible_iff.mpr ⟨?_, ?_⟩)
  · refine isUnbudgetedHardening_iff.mpr ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases i
      · exfalso; exact hi (mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩)
      · exfalso; exact hi (mem_floodedSubstations_iff.mpr ⟨0, by norm_num [witnessΔ]⟩)
      · simp [witnessSOPlan]
    · fin_cases i <;> [exact ⟨Or.inl rfl, by norm_num [witnessSOPlan, witnessGrid]⟩;
        exact ⟨Or.inr rfl, by norm_num [witnessSOPlan, witnessGrid]⟩;
        exact ⟨Or.inl rfl, by norm_num [witnessSOPlan, witnessGrid]⟩]
  · rw [hardeningCost_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_).trans ?_
    · intro i _ _; fin_cases i <;> norm_num [witnessGrid, witnessSOPlan]
    · rw [Fin.sum_univ_three]; norm_num [witnessGrid, witnessSOPlan]

private lemma witness_gridRecourse_eq {plan : HardeningPlan (Fin 3)}
    (hp : plan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3) (k : Fin 3) :
    gridRecourse witnessGrid witnessΔ k plan =
      if k = 0 then (if plan.height 0 = 2 then 3 else if plan.height 1 = 2 then 5 else 9)
      else if k = 1 then (if plan.height 1 = 2 then 5 else 9)
      else (if plan.height 1 = 2 then 0 else 3) := by
  obtain ⟨h0Le, h1Le, _, hNot⟩ := witness_feasible_bounds hp
  rw [gridRecourse_apply, witnessRecourse_eq plan.height _ (by fin_cases k <;> simp [witnessΔ])]
  fin_cases k <;> norm_num [witnessΔ] <;> norm_cast <;> split_ifs <;> omega

private lemma witness_soObjective_eq (plan : HardeningPlan (Fin 3))
    (hp : plan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3) :
    soObjective witnessGrid witnessΔ witnessProb plan =
      if plan.height 0 = 2 then 4
      else if plan.height 1 = 2 then 10 / 3
      else 7 := by
  obtain ⟨_, _, _, hNot⟩ := witness_feasible_bounds hp
  rw [soObjective_apply, Fin.sum_univ_three, witness_gridRecourse_eq hp 0,
    witness_gridRecourse_eq hp 1, witness_gridRecourse_eq hp 2]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  by_cases h0 : plan.height 0 = 2 <;> by_cases h1 : plan.height 1 = 2
  · exfalso; exact hNot ⟨by omega, by omega⟩
  · simp [h0, h1, witnessProb]; norm_num
  · simp [h0, h1, witnessProb]; norm_num
  · simp [h0, h1, witnessProb]; norm_num

private lemma witness_roObjective_eq (plan : HardeningPlan (Fin 3))
    (hp : plan ∈ firstStageFeasibleSet witnessGrid witnessΔ 3) :
    roObjective witnessGrid witnessΔ plan = if plan.height 1 = 2 then 5 else 9 := by
  obtain ⟨_, _, _, hNot⟩ := witness_feasible_bounds hp
  by_cases h1 : plan.height 1 = 2
  · have h0Ne : plan.height 0 ≠ 2 := fun h0 ↦ hNot ⟨by omega, by omega⟩
    simp only [h1, ↓reduceIte]
    refine le_antisymm (roObjective_le fun k ↦ ?_) ?_
    · rw [witness_gridRecourse_eq hp k]; fin_cases k <;> simp [h1, h0Ne]
    · have hLe := le_roObjective witnessGrid witnessΔ plan 1
      rw [witness_gridRecourse_eq hp 1] at hLe
      simpa [h1] using hLe
  · simp only [h1, ↓reduceIte]
    refine le_antisymm (roObjective_le fun k ↦ ?_) ?_
    · rw [witness_gridRecourse_eq hp k]
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h1]; split_ifs <;> norm_num
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, h1]; norm_num
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, h1]; norm_num
    · have hLe := le_roObjective witnessGrid witnessΔ plan 1
      rw [witness_gridRecourse_eq hp 1] at hLe
      simpa [h1] using hLe

/-- Joint non-vacuity witness on `witnessGrid`, `witnessΔ`, `witnessProb`, and `budget = 3`:
all standing assumptions hold together and `0 < L_WS^* < L_SO^* < L_SO(xBar) < L_RO^*` strictly
(with `0 < EVPI` and `0 < VSS`). -/
theorem joint_strict_witness :
    IsValidGrid witnessGrid ∧
      HasPositiveHardeningCost witnessGrid witnessΔ ∧
      IsProbWeights witnessProb ∧
      (∀ k : Fin 3, 0 < witnessProb k) ∧
      IsMVPOptimal (firstStageFeasibleSet witnessGrid witnessΔ 3) witnessProb
        (floodProfile witnessΔ) (gridRecourseProfile witnessGrid) witnessBarPlan ∧
      wsOptVal witnessGrid witnessΔ 3 witnessProb = 7 / 3 ∧
      soOptVal witnessGrid witnessΔ 3 witnessProb = 10 / 3 ∧
      gridEevVal witnessGrid witnessΔ witnessProb witnessBarPlan = 4 ∧
      roOptVal witnessGrid witnessΔ 3 = 5 ∧
      0 < wsOptVal witnessGrid witnessΔ 3 witnessProb ∧
      wsOptVal witnessGrid witnessΔ 3 witnessProb <
        soOptVal witnessGrid witnessΔ 3 witnessProb ∧
      soOptVal witnessGrid witnessΔ 3 witnessProb <
        gridEevVal witnessGrid witnessΔ witnessProb witnessBarPlan ∧
      gridEevVal witnessGrid witnessΔ witnessProb witnessBarPlan <
        roOptVal witnessGrid witnessΔ 3 ∧
      0 < gridEvpi witnessGrid witnessΔ 3 witnessProb ∧
      0 < gridVss witnessGrid witnessΔ 3 witnessProb witnessBarPlan := by
  have hMean0 : meanFloodScenario witnessΔ witnessProb 0 = 3 / 2 := by
    rw [meanFloodScenario_apply, Fin.sum_univ_three]
    norm_num [witnessΔ, witnessProb]
  have hMean1 : meanFloodScenario witnessΔ witnessProb 1 = 2 := by
    rw [meanFloodScenario_apply, Fin.sum_univ_three]
    norm_num [witnessΔ, witnessProb]
  have hMean2 : meanFloodScenario witnessΔ witnessProb 2 = 0 := by
    rw [meanFloodScenario_apply, Fin.sum_univ_three]
    norm_num [witnessΔ, witnessProb]
  have hMVP : IsMVPOptimal (firstStageFeasibleSet witnessGrid witnessΔ 3) witnessProb
      (floodProfile witnessΔ) (gridRecourseProfile witnessGrid) witnessBarPlan := by
    refine isMVPOptimal_iff.mpr ⟨witnessBarPlan_mem, isMinOn_iff.mpr fun plan hp ↦ ?_⟩
    rw [mvpObjective_apply, mvpObjective_apply, gridRecourseProfile_apply,
      gridRecourseProfile_apply, ← meanFloodScenario_def]
    obtain ⟨_, _, _, hNot⟩ := witness_feasible_bounds hp
    rw [witnessRecourse_eq witnessBarPlan.height _ (by rw [hMean2]; exact Nat.cast_nonneg _),
      witnessRecourse_eq plan.height _ (by rw [hMean2]; exact Nat.cast_nonneg _)]
    rw [hMean0, hMean1]
    have hBar0 : (3 / 2 : ℝ) ≤ (witnessBarPlan.height 0 : ℝ) := by norm_num [witnessBarPlan]
    have hBar1 : ¬ ((2 : ℝ) ≤ (witnessBarPlan.height 1 : ℝ)) := by norm_num [witnessBarPlan]
    simp only [hBar0, hBar1, ↓reduceIte]
    by_cases h0 : (3 / 2 : ℝ) ≤ (plan.height 0 : ℝ) <;>
      by_cases h1 : (2 : ℝ) ≤ (plan.height 1 : ℝ)
    · exfalso
      have hp0 : 0 < plan.height 0 := by
        by_contra hz
        have : plan.height 0 = 0 := by omega
        rw [this] at h0; norm_num at h0
      have hp1 : 0 < plan.height 1 := by
        by_contra hz
        have : plan.height 1 = 0 := by omega
        rw [this] at h1; norm_num at h1
      exact hNot ⟨hp0, hp1⟩
    · simp [h0, h1]
    · simp [h0, h1]; norm_num
    · simp [h0, h1]; norm_num
  have hWS : wsOptVal witnessGrid witnessΔ 3 witnessProb = 7 / 3 := by
    have hInf0 : sInf (gridRecourse witnessGrid witnessΔ 0 ''
        firstStageFeasibleSet witnessGrid witnessΔ 3) = 3 := by
      refine le_antisymm (csInf_le ((firstStageFeasibleSet_finite _ _ _).image _).bddBelow
        ⟨witnessBarPlan, witnessBarPlan_mem, ?_⟩) ?_
      · rw [witness_gridRecourse_eq witnessBarPlan_mem 0]
        norm_num [witnessBarPlan]
      · refine le_csInf ⟨_, witnessBarPlan, witnessBarPlan_mem, rfl⟩ ?_
        rintro _ ⟨plan, hp, rfl⟩
        rw [witness_gridRecourse_eq hp 0]
        simp only [↓reduceIte]
        split_ifs <;> norm_num
    have hInf1 : sInf (gridRecourse witnessGrid witnessΔ 1 ''
        firstStageFeasibleSet witnessGrid witnessΔ 3) = 5 := by
      refine le_antisymm (csInf_le ((firstStageFeasibleSet_finite _ _ _).image _).bddBelow
        ⟨witnessSOPlan, witnessSOPlan_mem, ?_⟩) ?_
      · rw [witness_gridRecourse_eq witnessSOPlan_mem 1]
        norm_num [witnessSOPlan]
      · refine le_csInf ⟨_, witnessSOPlan, witnessSOPlan_mem, rfl⟩ ?_
        rintro _ ⟨plan, hp, rfl⟩
        rw [witness_gridRecourse_eq hp 1]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> norm_num
    have hInf2 : sInf (gridRecourse witnessGrid witnessΔ 2 ''
        firstStageFeasibleSet witnessGrid witnessΔ 3) = 0 := by
      refine le_antisymm (csInf_le ((firstStageFeasibleSet_finite _ _ _).image _).bddBelow
        ⟨witnessSOPlan, witnessSOPlan_mem, ?_⟩) ?_
      · rw [witness_gridRecourse_eq witnessSOPlan_mem 2]
        norm_num [witnessSOPlan]
      · refine le_csInf ⟨_, witnessSOPlan, witnessSOPlan_mem, rfl⟩ ?_
        rintro _ ⟨plan, _, rfl⟩
        exact gridRecourse_nonneg witnessGrid_isValidGrid witnessΔ 2 plan
    rw [wsOptVal_def, waitAndSeeVal_apply, Fin.sum_univ_three, hInf0, hInf1, hInf2]
    norm_num [witnessProb]
  have hSO : soOptVal witnessGrid witnessΔ 3 witnessProb = 10 / 3 := by
    rw [soOptVal_apply]
    refine le_antisymm (csInf_le ((firstStageFeasibleSet_finite _ _ _).image _).bddBelow
      ⟨witnessSOPlan, witnessSOPlan_mem, ?_⟩) ?_
    · rw [witness_soObjective_eq _ witnessSOPlan_mem]
      norm_num [witnessSOPlan]
    · refine le_csInf ⟨_, witnessSOPlan, witnessSOPlan_mem, rfl⟩ ?_
      rintro _ ⟨plan, hp, rfl⟩
      rw [witness_soObjective_eq _ hp]
      split_ifs <;> norm_num
  have hEEV : gridEevVal witnessGrid witnessΔ witnessProb witnessBarPlan = 4 := by
    rw [gridEevVal_eq_soObjective, witness_soObjective_eq _ witnessBarPlan_mem]
    norm_num [witnessBarPlan]
  have hRO : roOptVal witnessGrid witnessΔ 3 = 5 := by
    rw [roOptVal_apply]
    refine le_antisymm (csInf_le (bddBelow_roObjective _ _ _)
      ⟨witnessSOPlan, witnessSOPlan_mem, ?_⟩) ?_
    · rw [witness_roObjective_eq _ witnessSOPlan_mem]
      norm_num [witnessSOPlan]
    · refine le_csInf ⟨_, witnessSOPlan, witnessSOPlan_mem, rfl⟩ ?_
      rintro _ ⟨plan, hp, rfl⟩
      rw [witness_roObjective_eq _ hp]
      split_ifs <;> norm_num
  refine ⟨witnessGrid_isValidGrid, witnessGrid_hasPositiveHardeningCost,
    witnessProb_isProbWeights, witnessProb_pos, hMVP, hWS, hSO, hEEV, hRO,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [gridEvpi_apply, hSO, hWS]; norm_num
  · rw [gridVss_apply, ← gridEevVal_eq_soObjective, hEEV, hSO]; norm_num

end JointStrictWitness

section ErrataCounterexamples

/-- Erratum 1 (`model.tex:219`): on a valid 2-bus, 1-branch grid with `B_0 = 1` and `F_0 = 1`,
the paper's bound `F_0 + 2 * π * B_0` is strictly larger than `2 * π * B_0`, yet `mAngle = 2 * π`
already suffices for full equivalence between big-M and exact DC dispatch feasibility. -/
theorem erratum_angle_bigM_not_minimal :
    ∃ (G : SubstationGrid (Fin 1) (Fin 2) (Fin 1)) (mAngle : Fin 1 → ℝ),
      IsValidGrid G ∧
      (∀ r : Fin 1, mAngle r < G.thermalLimit r + 2 * Real.pi * G.susceptance r) ∧
      (∀ d : PowerFlowDispatch (Fin 2) (Fin 1),
        IsBigMDispatchFeasible G mAngle d ↔ IsExactDispatchFeasible G d) := by
  let G : SubstationGrid (Fin 1) (Fin 2) (Fin 1) :=
    { substation := fun _ ↦ 0
      fromBus := fun _ ↦ 0
      toBus := fun _ ↦ 1
      slackBus := 0
      susceptance := fun _ ↦ 1
      thermalLimit := fun _ ↦ 1
      load := fun _ ↦ 0
      genMin := fun _ ↦ 0
      genMax := fun _ ↦ 0
      fixedCost := fun _ ↦ 0
      varCost := fun _ ↦ 0
      maxHardening := fun _ ↦ 0 }
  let mAngle : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi
  have hG : IsValidGrid G :=
    isValidGrid_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨G, mAngle, hG, fun _ ↦ ?_, fun d ↦ ?_⟩
  · dsimp only [mAngle, G]; linarith
  · exact isBigMDispatchFeasible_iff_isExactDispatchFeasible (fun _ ↦ zero_le_one)
      (fun _ ↦ by simp [mAngle, G])

private def singleBusGrid (fixed : ℝ) (hMax : ℕ) : SubstationGrid (Fin 1) (Fin 1) (Fin 0) where
  substation := fun _ ↦ 0
  fromBus := Fin.elim0
  toBus := Fin.elim0
  slackBus := 0
  susceptance := Fin.elim0
  thermalLimit := Fin.elim0
  load := fun _ ↦ 1
  genMin := fun _ ↦ 0
  genMax := fun _ ↦ 1
  fixedCost := fun _ ↦ fixed
  varCost := fun _ ↦ 1
  maxHardening := fun _ ↦ hMax

private lemma singleBusGrid_isValidGrid {fixed : ℝ} (hFixed : 0 ≤ fixed) (hMax : ℕ) :
    IsValidGrid (singleBusGrid fixed hMax) :=
  isValidGrid_iff.mpr
    ⟨fun _ ↦ zero_le_one, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨hFixed, zero_le_one⟩⟩

private def unitDispatch : PowerFlowDispatch (Fin 1) (Fin 0) where
  busOp := fun _ ↦ 1
  loadServed := fun _ ↦ 1
  genPower := fun _ ↦ 1
  genCommit := fun _ ↦ 1
  angle := fun _ ↦ 0
  branchFlow := Fin.elim0

private lemma singleBusGrid_unitDispatch_base (fixed : ℝ) (hMax : ℕ) :
    IsBaseDispatchFeasible (singleBusGrid fixed hMax) unitDispatch :=
  isBaseDispatchFeasible_iff.mpr
    ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
      fun _ ↦ le_rfl,
      fun _ ↦ by dsimp only [unitDispatch, singleBusGrid]; constructor <;> norm_num,
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun _ ↦ by simp [unitDispatch],
      fun _ ↦ by dsimp only [unitDispatch]; constructor <;> linarith [Real.pi_pos], rfl⟩

private lemma singleBusGrid_unitDispatch_zeroShed (fixed : ℝ) (hMax : ℕ) :
    IsZeroShedDispatchFeasible (singleBusGrid fixed hMax) unitDispatch :=
  isZeroShedDispatchFeasible_iff.mpr
    ⟨singleBusGrid_unitDispatch_base fixed hMax, fun _ ↦ rfl, fun r ↦ Fin.elim0 r⟩

private lemma singleBusGrid_recourseIndicatorVal {fixed : ℝ} (hFixed : 0 ≤ fixed) (hMax : ℕ)
    (h : Fin 1 → ℕ) (δ : Fin 1 → ℝ) :
    recourseIndicatorVal (singleBusGrid fixed hMax) h δ =
      if δ 0 ≤ (h 0 : ℝ) then 0 else 1 := by
  have hG := singleBusGrid_isValidGrid hFixed hMax
  by_cases hLe : δ 0 ≤ (h 0 : ℝ)
  · simp only [hLe, ↓reduceIte]
    refine le_antisymm ?_ (recourseIndicatorVal_nonneg hG h δ)
    have hZ := singleBusGrid_unitDispatch_zeroShed fixed hMax
    have hExact := (isZeroShedDispatchFeasible_iff_exact_fullLoad.mp hZ).1
    have hInd : IsIndicatorRecourseFeasible (singleBusGrid fixed hMax) h δ unitDispatch :=
      isIndicatorRecourseFeasible_iff.mpr ⟨fun j ↦ by
        fin_cases j
        exact (exactBusOp_eq_one_of_le (G := singleBusGrid fixed hMax) (by
          simpa [singleBusGrid] using hLe)).symm, hExact⟩
    have hS0 : totalLoadShed (singleBusGrid fixed hMax) unitDispatch = 0 := by
      rw [totalLoadShed_def, Fin.sum_univ_one]
      norm_num [unitDispatch, singleBusGrid]
    rw [recourseIndicatorVal_def]
    exact (csInf_le (bddBelow_totalLoadShed_indicator hG h δ) ⟨unitDispatch, hInd, rfl⟩).trans_eq
      hS0
  · have hLt : (h 0 : ℝ) < δ 0 := not_le.mp hLe
    simp only [hLe, ↓reduceIte]
    rw [recourseIndicatorVal_def]
    refine le_antisymm (csInf_le (bddBelow_totalLoadShed_indicator hG h δ)
      ⟨zeroFlowDispatch _, zeroFlowDispatch_isIndicatorRecourseFeasible hG h δ, by
        rw [totalLoadShed_zeroFlowDispatch, Fin.sum_univ_one]; rfl⟩) ?_
    refine le_csInf ⟨_, zeroFlowDispatch _, zeroFlowDispatch_isIndicatorRecourseFeasible hG h δ,
      rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hd
    obtain ⟨hdBase, _, _⟩ := isExactDispatchFeasible_iff.mp hdExact
    have hz0 : d.busOp 0 = 0 :=
      (hdOp 0).trans (exactBusOp_eq_zero_of_lt (G := singleBusGrid fixed hMax) (by
        simpa [singleBusGrid] using hLt))
    have hs0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hz0
    rw [totalLoadShed_def, Fin.sum_univ_one, hs0]
    norm_num [singleBusGrid]

/-- Note 2 (`model.tex:251`): equality `L_SO(x_R) = L_RO(x_R)` in Eq. (8d) (`model.tex:245`)
can hold without load shed values matching across all scenarios when some scenario has probability
`0`. -/
theorem erratum_eq_equal_load_shed_requires_pos_prob :
    ∃ (G : SubstationGrid (Fin 1) (Fin 1) (Fin 0)) (Δ : Fin 1 → Fin 2 → ℕ)
      (p : Fin 2 → ℝ) (xR : HardeningPlan (Fin 1)),
      IsValidGrid G ∧ IsProbWeights p ∧ xR ∈ firstStageFeasibleSet G Δ 0 ∧
      soObjective G Δ p xR = roObjective G Δ xR ∧
      gridRecourse G Δ 0 xR ≠ gridRecourse G Δ 1 xR := by
  let G := singleBusGrid 1 1
  let Δ : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![1, 0]
  let p : Fin 2 → ℝ := ![1, 0]
  let xR : HardeningPlan (Fin 1) := zeroHardeningPlan (Fin 1)
  have hG : IsValidGrid G := singleBusGrid_isValidGrid zero_le_one 1
  have hp : IsProbWeights p := isProbWeights_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hxR : xR ∈ firstStageFeasibleSet G Δ 0 :=
    mem_firstStageFeasibleSet_iff.mpr (zeroHardeningPlan_isFirstStageFeasible G Δ le_rfl)
  have hr0 : gridRecourse G Δ 0 xR = 1 := by
    rw [gridRecourse_apply, singleBusGrid_recourseIndicatorVal zero_le_one 1]
    norm_num [xR, Δ]
  have hr1 : gridRecourse G Δ 1 xR = 0 := by
    rw [gridRecourse_apply, singleBusGrid_recourseIndicatorVal zero_le_one 1]
    norm_num [xR, Δ]
  have hRO : roObjective G Δ xR = 1 := by
    refine le_antisymm (roObjective_le fun k ↦ ?_) ?_
    · fin_cases k
      · exact hr0.le
      · exact hr1.le.trans zero_le_one
    · exact le_of_eq_of_le hr0.symm (le_roObjective G Δ xR 0)
  have hSO : soObjective G Δ p xR = 1 := by
    rw [soObjective_apply, Fin.sum_univ_two, hr0, hr1]
    norm_num [p]
  exact ⟨G, Δ, p, xR, hG, hp, hxR, hSO.trans hRO.symm, by linarith⟩

/-- Companion to Note 2 (`results.tex:12`): when some scenario has probability `0`,
`soOptVal G Δ budget p = 0` does not imply `roOptVal G Δ budget = 0`, and the minimum zero-shed
budget for `SO` can be strictly smaller than `minZeroShedBudget`. -/
theorem erratum_zero_shed_budget_requires_pos_prob :
    ∃ (G : SubstationGrid (Fin 1) (Fin 1) (Fin 0)) (Δ : Fin 1 → Fin 2 → ℕ) (p : Fin 2 → ℝ),
      IsValidGrid G ∧ IsProbWeights p ∧ HasPositiveHardeningCost G Δ ∧
      soOptVal G Δ 0 p = 0 ∧ roOptVal G Δ 0 ≠ 0 ∧
      sInf {b : ℝ | 0 ≤ b ∧ soOptVal G Δ b p = 0} < minZeroShedBudget G Δ := by
  let G := singleBusGrid 1 1
  let Δ : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![0, 1]
  let p : Fin 2 → ℝ := ![1, 0]
  let plan1 : HardeningPlan (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  have hG : IsValidGrid G := singleBusGrid_isValidGrid zero_le_one 1
  have hp : IsProbWeights p := isProbWeights_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hPosCost : HasPositiveHardeningCost G Δ :=
    hasPositiveHardeningCost_iff.mpr fun i _ ↦ Or.inr (by norm_num [G, singleBusGrid])
  have hFlood0 : (0 : Fin 1) ∈ floodedSubstations Δ :=
    mem_floodedSubstations_iff.mpr ⟨1, by norm_num [Δ]⟩
  have hSub : floodedSubstationFinset Δ = Finset.univ := by
    ext i; fin_cases i; simp [hFlood0]
  have hSO0 : soOptVal G Δ 0 p = 0 := by
    refine le_antisymm ?_ (soOptVal_nonneg hG Δ le_rfl hp.nonneg)
    have hMem := mem_firstStageFeasibleSet_iff.mpr
      (zeroHardeningPlan_isFirstStageFeasible G Δ le_rfl)
    have hObj0 : soObjective G Δ p (zeroHardeningPlan (Fin 1)) = 0 := by
      rw [soObjective_apply, Fin.sum_univ_two, gridRecourse_apply, gridRecourse_apply,
        singleBusGrid_recourseIndicatorVal zero_le_one 1,
        singleBusGrid_recourseIndicatorVal zero_le_one 1]
      norm_num [Δ, p]
    exact (soOptVal_le_soObjective G Δ 0 p hMem).trans_eq hObj0
  have hRO1 : roOptVal G Δ 0 = 1 := by
    obtain ⟨xR, hxR, _, hxREq⟩ := exists_optimal_ro G Δ le_rfl
    have hH0 : xR.height 0 = 0 := height_eq_zero_of_budget_zero hG hPosCost hxR 0
    have hr0 : gridRecourse G Δ 0 xR = 0 := by
      rw [gridRecourse_apply, singleBusGrid_recourseIndicatorVal zero_le_one 1, hH0]
      norm_num [Δ]
    have hr1 : gridRecourse G Δ 1 xR = 1 := by
      rw [gridRecourse_apply, singleBusGrid_recourseIndicatorVal zero_le_one 1, hH0]
      norm_num [Δ]
    have hObj1 : roObjective G Δ xR = 1 := by
      refine le_antisymm (roObjective_le fun k ↦ ?_) ?_
      · fin_cases k
        · exact hr0.le.trans zero_le_one
        · exact hr1.le
      · exact le_of_eq_of_le hr1.symm (le_roObjective G Δ xR 1)
    exact hxREq.symm.trans hObj1
  have hZ1 : IsZeroShedPlan G Δ plan1 := by
    refine isZeroShedPlan_iff.mpr ⟨?_, fun k ↦ ?_⟩
    · refine isUnbudgetedHardening_iff.mpr
        ⟨fun i hi ↦ by fin_cases i; exact (hi hFlood0).elim, fun i _ ↦ ?_⟩
      fin_cases i
      exact ⟨Or.inr rfl, by norm_num [plan1, G, singleBusGrid]⟩
    · refine ⟨unitDispatch, fun j ↦ ?_, singleBusGrid_unitDispatch_zeroShed 1 1⟩
      fin_cases j
      have hLe : (Δ 0 k : ℝ) ≤ (plan1.height 0 : ℝ) := by fin_cases k <;> norm_num [Δ, plan1]
      exact (exactBusOp_eq_one_of_le (G := G) (by simpa [G, singleBusGrid] using hLe)).symm
  have hMinBudget : (2 : ℝ) ≤ minZeroShedBudget G Δ := by
    rw [minZeroShedBudget_def]
    refine le_csInf ⟨_, plan1, hZ1, rfl⟩ ?_
    rintro _ ⟨plan, hZ, rfl⟩
    obtain ⟨hUnbud, hSat⟩ := isZeroShedPlan_iff.mp hZ
    obtain ⟨d, hdOp, hdZero⟩ := hSat 1
    have hxGe1 : 1 ≤ plan.height 0 := by
      by_contra hLt1
      have hH0 : plan.height 0 = 0 := by omega
      have hLt : (plan.height 0 : ℝ) < (Δ 0 1 : ℝ) := by rw [hH0]; norm_num [Δ]
      have hb0 : d.busOp 0 = 0 :=
        (hdOp 0).trans (exactBusOp_eq_zero_of_lt (G := G) (by simpa [G, singleBusGrid] using hLt))
      obtain ⟨hdBase, hdFull, _⟩ := isZeroShedDispatchFeasible_iff.mp hdZero
      have hs0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hb0
      have hs1 : d.loadServed 0 = 1 := hdFull 0
      linarith
    obtain ⟨hBin, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 0 hFlood0
    have hy1 : plan.choose 0 = 1 := by
      rcases hBin with hy0 | hy1
      · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
      · exact hy1
    have hxLe1 : plan.height 0 ≤ 1 := hUnbud.height_le 0
    have hxEq1 : plan.height 0 = 1 := by omega
    rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy1, hxEq1]
    norm_num [G, singleBusGrid]
  have hInfLe0 : sInf {b : ℝ | 0 ≤ b ∧ soOptVal G Δ b p = 0} ≤ 0 :=
    csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨le_rfl, hSO0⟩
  refine ⟨G, Δ, p, hG, hp, hPosCost, hSO0, ?_, ?_⟩
  · rw [hRO1]; exact one_ne_zero
  · linarith

/-- Erratum 3 (`results.tex:57`): when the mean flood height `meanFloodScenario Δ p` is fractional
with `0 < δ̄ - x < 1/2`, the big-M linking inequalities `(1 - z) * M₁ ≥ δ̄ - x` and
`2 * z * M₂ ≥ 1 - 2(δ̄ - x)` are infeasible for all `M₁, M₂` and all binary `z`, whereas exact
indicator recourse (`IsIndicatorRecourseFeasible`) remains feasible. -/
theorem erratum_ev_fractional_mean_bigM_infeasible :
    ∃ (G : SubstationGrid (Fin 1) (Fin 1) (Fin 0)) (Δ : Fin 1 → Fin 2 → ℕ)
      (p : Fin 2 → ℝ) (x : Fin 1 → ℕ),
      IsValidGrid G ∧ IsProbWeights p ∧
      (∀ mLink1 mLink2 : Fin 1 → ℝ, ∀ busOp : Fin 1 → ℝ,
        IsBinary (busOp 0) →
        ¬ ((1 - busOp 0) * mLink1 0 ≥ meanFloodScenario Δ p 0 - (x 0 : ℝ) ∧
          2 * busOp 0 * mLink2 0 ≥ 1 - 2 * (meanFloodScenario Δ p 0 - (x 0 : ℝ)))) ∧
      ∃ d : PowerFlowDispatch (Fin 1) (Fin 0),
        IsIndicatorRecourseFeasible G x (meanFloodScenario Δ p) d := by
  let G := singleBusGrid 1 1
  let Δ : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![0, 1]
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let x : Fin 1 → ℕ := 0
  have hG : IsValidGrid G := singleBusGrid_isValidGrid zero_le_one 1
  have hp : IsProbWeights p := isProbWeights_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hMean : meanFloodScenario Δ p 0 = 1 / 4 := by
    rw [meanFloodScenario_apply, Fin.sum_univ_two]
    norm_num [Δ, p]
  refine ⟨G, Δ, p, x, hG, hp, fun mLink1 mLink2 busOp hBin ⟨hL1, hL2⟩ ↦ ?_,
    zeroFlowDispatch _, zeroFlowDispatch_isIndicatorRecourseFeasible hG x _⟩
  rw [hMean] at hL1 hL2
  rcases hBin with h0 | h1
  · rw [h0] at hL2; norm_num [x] at hL2
  · rw [h1] at hL1; norm_num [x] at hL1

/-- Erratum 4 (`results.tex:116`): due to discreteness of `(y, x)`, an intermediate budget
`1 ∈ (0, minZeroShedBudget)` is never attained as the hardening cost of any `TDM_SO`-optimal plan
for any `ω ≥ 0` (contradicting existence), while an interior realized budget
`3 ∈ (0, minZeroShedBudget)` is optimal across `ω ∈ [4, 6]` (contradicting uniqueness). -/
theorem erratum_opti_budget_discrete_omega :
    ∃ (G : SubstationGrid (Fin 1) (Fin 1) (Fin 0)) (Δ : Fin 1 → Fin 2 → ℕ) (p : Fin 2 → ℝ)
      (plan3 : HardeningPlan (Fin 1)),
      IsValidGrid G ∧ IsProbWeights p ∧ 0 < minZeroShedBudget G Δ ∧
      ((1 : ℝ) ∈ Set.Ioo 0 (minZeroShedBudget G Δ) ∧
        ∀ ω : ℝ, 0 ≤ ω → ∀ plan ∈ unbudgetedHardeningSet G Δ,
          IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) plan →
            hardeningCost G Δ plan ≠ 1) ∧
      (plan3 ∈ unbudgetedHardeningSet G Δ ∧
        hardeningCost G Δ plan3 ∈ Set.Ioo 0 (minZeroShedBudget G Δ) ∧
        ∀ ω ∈ Set.Icc (4 : ℝ) 6,
          IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) plan3) := by
  let G := singleBusGrid 2 2
  let Δ : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![1, 2]
  let p : Fin 2 → ℝ := ![5 / 6, 1 / 6]
  let plan3 : HardeningPlan (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  let plan4 : HardeningPlan (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ 2⟩
  have hG : IsValidGrid G := singleBusGrid_isValidGrid (by norm_num) 2
  have hp : IsProbWeights p := isProbWeights_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hFlood0 : (0 : Fin 1) ∈ floodedSubstations Δ :=
    mem_floodedSubstations_iff.mpr ⟨0, by norm_num [Δ]⟩
  have hSub : floodedSubstationFinset Δ = Finset.univ := by
    ext i; fin_cases i; simp [hFlood0]
  have hRec : ∀ (h : Fin 1 → ℕ) (δ : Fin 1 → ℝ),
      recourseIndicatorVal G h δ = if δ 0 ≤ (h 0 : ℝ) then 0 else 1 :=
    singleBusGrid_recourseIndicatorVal (by norm_num) 2
  have hZ4 : IsZeroShedPlan G Δ plan4 := by
    refine isZeroShedPlan_iff.mpr ⟨?_, fun k ↦ ?_⟩
    · refine isUnbudgetedHardening_iff.mpr
        ⟨fun i hi ↦ by fin_cases i; exact (hi hFlood0).elim, fun i _ ↦ ?_⟩
      fin_cases i
      exact ⟨Or.inr rfl, by norm_num [plan4, G, singleBusGrid]⟩
    · refine ⟨unitDispatch, fun j ↦ ?_, singleBusGrid_unitDispatch_zeroShed 2 2⟩
      fin_cases j
      have hLe : (Δ 0 k : ℝ) ≤ (plan4.height 0 : ℝ) := by fin_cases k <;> norm_num [Δ, plan4]
      exact (exactBusOp_eq_one_of_le (G := G) (by simpa [G, singleBusGrid] using hLe)).symm
  have hMinBudget : minZeroShedBudget G Δ = 4 := by
    rw [minZeroShedBudget_def]
    have hBdd : BddBelow (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan}) :=
      ⟨0, fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ hardeningCost_nonneg hG (isZeroShedPlan_iff.mp hq).1⟩
    refine le_antisymm ?_ ?_
    · have hC4 : hardeningCost G Δ plan4 = 4 := by
        rw [hardeningCost_def, hSub, Fin.sum_univ_one]
        norm_num [G, singleBusGrid, plan4]
      exact (csInf_le hBdd ⟨plan4, hZ4, rfl⟩).trans_eq hC4
    · refine le_csInf ⟨_, plan4, hZ4, rfl⟩ ?_
      rintro _ ⟨plan, hZ, rfl⟩
      obtain ⟨hUnbud, hSat⟩ := isZeroShedPlan_iff.mp hZ
      obtain ⟨d, hdOp, hdZero⟩ := hSat 1
      have hxGe2 : 2 ≤ plan.height 0 := by
        by_contra hLt2
        have hLt : (plan.height 0 : ℝ) < (Δ 0 1 : ℝ) := by
          have : plan.height 0 ≤ 1 := by omega
          have hR : (plan.height 0 : ℝ) ≤ 1 := by exact_mod_cast this
          norm_num [Δ]
          linarith
        have hb0 : d.busOp 0 = 0 :=
          (hdOp 0).trans (exactBusOp_eq_zero_of_lt (G := G) (by
            simpa [G, singleBusGrid] using hLt))
        obtain ⟨hdBase, hdFull, _⟩ := isZeroShedDispatchFeasible_iff.mp hdZero
        have hs0 := loadServed_eq_zero_of_busOp_eq_zero hdBase hb0
        have hs1 : d.loadServed 0 = 1 := hdFull 0
        linarith
      obtain ⟨hBin, _⟩ := (isUnbudgetedHardening_iff.mp hUnbud).2 0 hFlood0
      have hy1 : plan.choose 0 = 1 := by
        rcases hBin with hy0 | hy1
        · have hx0 := hUnbud.height_eq_zero_of_choose_eq_zero hy0; omega
        · exact hy1
      have hxLe2 : plan.height 0 ≤ 2 := hUnbud.height_le 0
      have hxEq2 : plan.height 0 = 2 := by omega
      rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy1, hxEq2]
      norm_num [G, singleBusGrid]
  have hCases : ∀ plan ∈ unbudgetedHardeningSet G Δ,
      (hardeningCost G Δ plan = 0 ∧ soObjective G Δ p plan = 1) ∨
      (hardeningCost G Δ plan = 2 ∧ soObjective G Δ p plan = 1) ∨
      (hardeningCost G Δ plan = 3 ∧ soObjective G Δ p plan = 1 / 6) ∨
      (hardeningCost G Δ plan = 4 ∧ soObjective G Δ p plan = 0) := by
    intro plan hpU
    have hpU' := mem_unbudgetedHardeningSet_iff.mp hpU
    obtain ⟨hBin, _⟩ := (isUnbudgetedHardening_iff.mp hpU').2 0 hFlood0
    have hSO : soObjective G Δ p plan =
        (5 / 6 : ℝ) * (if (1 : ℝ) ≤ (plan.height 0 : ℝ) then 0 else 1) +
        (1 / 6 : ℝ) * (if (2 : ℝ) ≤ (plan.height 0 : ℝ) then 0 else 1) := by
      rw [soObjective_apply, Fin.sum_univ_two, gridRecourse_apply, gridRecourse_apply,
        hRec, hRec]
      norm_num [p, Δ]
    rcases hBin with hy0 | hy1
    · left
      have hx0 := hpU'.height_eq_zero_of_choose_eq_zero hy0
      refine ⟨?_, ?_⟩
      · rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy0, hx0]; norm_num [G, singleBusGrid]
      · rw [hSO, hx0]; norm_num
    · have hxLe2 : plan.height 0 ≤ 2 := hpU'.height_le 0
      rcases Nat.le_succ_iff.mp hxLe2 with hxLe1 | hx2
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxLe1 with hx0 | hx1
        · right; left
          refine ⟨?_, ?_⟩
          · rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy1, hx0]; norm_num [G, singleBusGrid]
          · rw [hSO, hx0]; norm_num
        · right; right; left
          refine ⟨?_, ?_⟩
          · rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy1, hx1]; norm_num [G, singleBusGrid]
          · rw [hSO, hx1]; norm_num
      · right; right; right
        refine ⟨?_, ?_⟩
        · rw [hardeningCost_def, hSub, Fin.sum_univ_one, hy1, hx2]; norm_num [G, singleBusGrid]
        · rw [hSO, hx2]; norm_num
  have hP3Mem : plan3 ∈ unbudgetedHardeningSet G Δ := by
    refine mem_unbudgetedHardeningSet_iff.mpr (isUnbudgetedHardening_iff.mpr
      ⟨fun i hi ↦ by fin_cases i; exact (hi hFlood0).elim, fun i _ ↦ ?_⟩)
    fin_cases i
    exact ⟨Or.inr rfl, by norm_num [plan3, G, singleBusGrid]⟩
  have hP3Cost : hardeningCost G Δ plan3 = 3 := by
    rw [hardeningCost_def, hSub, Fin.sum_univ_one]
    norm_num [G, singleBusGrid, plan3]
  have hP3SO : soObjective G Δ p plan3 = 1 / 6 := by
    rcases hCases plan3 hP3Mem with h0 | h2 | h3 | h4
    · linarith [h0.1, hP3Cost]
    · linarith [h2.1, hP3Cost]
    · exact h3.2
    · linarith [h4.1, hP3Cost]
  refine ⟨G, Δ, p, plan3, hG, hp, ?_, ⟨?_, fun ω _ plan hpU _ ↦ ?_⟩, hP3Mem, ?_,
      fun ω hω ↦ isMinOn_iff.mpr fun plan hpU ↦ ?_⟩
  · rw [hMinBudget]; norm_num
  · rw [hMinBudget]; norm_num
  · rcases hCases plan hpU with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> linarith
  · rw [hMinBudget, hP3Cost]; norm_num
  · obtain ⟨hωLo, hωHi⟩ := hω
    rw [tdmSOObjective_def, tdmSOObjective_def, hP3Cost, hP3SO]
    rcases hCases plan hpU with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;>
      rw [hc, hs] <;> linarith

end ErrataCounterexamples

end Papers.arxiv_2302_10408
