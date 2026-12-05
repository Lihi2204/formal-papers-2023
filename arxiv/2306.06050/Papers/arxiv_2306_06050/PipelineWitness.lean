module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import Papers.arxiv_2306_06050.HybridHistory
public import Papers.arxiv_2306_06050.HybridScoringMetrics

/-!
# End-to-End Multi-Round MILP Pipeline Witness (`arXiv:2306.06050v2`)

Joint non-vacuity witness exercising the full Gomory mixed-integer (GMI) cut-selection and
history-augmented hybrid branching pipeline formalized for Mark Turner, Timo Berthold, Mathieu
Besançon, and Thorsten Koch, *"Branching via Cutting Plane Selection: Improving Hybrid Branching"*
(`arXiv:2306.06050v2`).

On the compact 2-constraint, 5-variable standard-form MILP defined by `pipelineMatrix`,
`pipelineRhs` (with second-round right-hand side `pipelineRhsRoundTwo`), integer-constrained
coordinate set `pipelineIntVars`, linear objective `pipelineObj`, and simplex basis
`pipelineBasis` (`carrier = {0, 1}`), the main theorem `endToEndMilpPipeline` certifies
simultaneously:

1. LP relaxation nonemptiness and compactness, MILP feasibility, and LP optimality of
   `pipelineBasis.basicSol pipelineRhs` with two fractional basic integer variables `{0, 1}`.
2. All four cut-hierarchy memberships (`IsSplitCut`, `IsIntersectionCut`, `IsDisjunctiveCut`,
   `IsClassicalCut`) and strict GMI efficacy dominance over weak-GMI on both basic rows.
3. Exact fractional basic integer candidate identification (`branchingCandidates = {0, 1}`) and
   two-round GMI history normalization and overwriting via `SeparationRoundObs.ofTableauCuts`
   (certified equal to `SeparationRoundObs.ofSimplexBasis`) and `foldGMIHistory`, together with
   full root candidate initialisation (`initProportion = 1`).
4. Unique `gmi-10^{-5}` tie-breaking toward the higher most-recent normalised GMI efficacy and
   strict preservation of base hybrid score margins exceeding `10^{-5}`.

## Main declarations

- `Papers.arxiv_2306_06050.pipelineMatrix`, `Papers.arxiv_2306_06050.pipelineMatrix_def`.
- `Papers.arxiv_2306_06050.pipelineRhs`, `Papers.arxiv_2306_06050.pipelineRhs_def`,
  `Papers.arxiv_2306_06050.pipelineRhsRoundTwo`,
  `Papers.arxiv_2306_06050.pipelineRhsRoundTwo_def`.
- `Papers.arxiv_2306_06050.pipelineIntVars`, `Papers.arxiv_2306_06050.pipelineIntVars_def`,
  `Papers.arxiv_2306_06050.pipelineObj`, `Papers.arxiv_2306_06050.pipelineObj_def`.
- `Papers.arxiv_2306_06050.pipelineBasis`, `Papers.arxiv_2306_06050.pipelineBasis_carrier`,
  `Papers.arxiv_2306_06050.branchingCandidates_pipelineRhs`,
  `Papers.arxiv_2306_06050.branchingCandidates_pipelineRhsRoundTwo`.
- `Papers.arxiv_2306_06050.endToEndMilpPipeline`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
strictly inside `namespace Papers.arxiv_2306_06050`.
-/

public section
open Set Optimization
open scoped Matrix
namespace Papers.arxiv_2306_06050

/-! ### Joint end-to-end multi-round MILP pipeline witness -/

section EndToEndPipeline

/-- Constraint matrix of the 2-row, 5-variable standard-form MILP:
`x_0 + 2 x_2 + x_3 = b_0` and `x_1 + (13/10) x_2 + (2/5) x_4 = b_1` with `x ≥ 0`. -/
noncomputable def pipelineMatrix : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun r ↦ if r = 0 then ![1, 0, 2, 1, 0] else ![0, 1, 13 / 10, 0, 2 / 5]

/-- Unfolding identity for `pipelineMatrix`. -/
theorem pipelineMatrix_def :
    pipelineMatrix =
      Matrix.of fun r ↦ if r = 0 then ![1, 0, 2, 1, 0] else ![0, 1, 13 / 10, 0, 2 / 5] := by
  unfold pipelineMatrix; rfl

/-- Root-round right-hand side `![1 / 2, 1 / 2]`. -/
noncomputable def pipelineRhs : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Unfolding identity for `pipelineRhs`. -/
theorem pipelineRhs_def : pipelineRhs = ![1 / 2, 1 / 2] := by
  unfold pipelineRhs; rfl

/-- Second-round right-hand side `![3 / 4, 1 / 2]` exercising history overwriting. -/
noncomputable def pipelineRhsRoundTwo : Fin 2 → ℝ := ![3 / 4, 1 / 2]

/-- Unfolding identity for `pipelineRhsRoundTwo`. -/
theorem pipelineRhsRoundTwo_def : pipelineRhsRoundTwo = ![3 / 4, 1 / 2] := by
  unfold pipelineRhsRoundTwo; rfl

/-- Integer-constrained coordinate set `{0, 1, 2}` (variables `3, 4` are continuous). -/
def pipelineIntVars : Set (Fin 5) := {0, 1, 2}

/-- Unfolding identity for `pipelineIntVars`. -/
theorem pipelineIntVars_def : pipelineIntVars = {0, 1, 2} := by
  unfold pipelineIntVars; rfl

/-- Linear objective `![-1, -1, 0, 0, 0]` minimizing `-x_0 - x_1`. -/
def pipelineObj : Fin 5 → ℝ := ![-1, -1, 0, 0, 0]

/-- Unfolding identity for `pipelineObj`. -/
theorem pipelineObj_def : pipelineObj = ![-1, -1, 0, 0, 0] := by
  unfold pipelineObj; rfl

/-- Simplex basis `carrier = {0, 1}` of `pipelineMatrix` (identity basic columns). -/
noncomputable def pipelineBasis : SimplexBasis pipelineMatrix :=
  have h2 : (Finset.univ : Finset ({0, 1} : Finset (Fin 5))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp_all
  SimplexBasis.mkOfLinearInv ({0, 1} : Finset (Fin 5))
    { toFun := fun y j ↦ if j.1 = 0 then y 0 else y 1
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ by
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
      · change ∑ k : ({0, 1} : Finset (Fin 5)), pipelineMatrix 0 k.1 * v k = v ⟨0, hj⟩
        rw [h2, Finset.sum_pair (by decide)]; simp [pipelineMatrix_def]
      · change ∑ k : ({0, 1} : Finset (Fin 5)), pipelineMatrix 1 k.1 * v k = v ⟨1, hj⟩
        rw [h2, Finset.sum_pair (by decide)]; simp [pipelineMatrix_def])
    (fun y r ↦ by
      rw [h2, Finset.sum_pair (by decide)]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [pipelineMatrix_def])

/-- The carrier finset of `pipelineBasis` is `{0, 1}`. -/
@[simp, grind =]
theorem pipelineBasis_carrier : pipelineBasis.carrier = {0, 1} := by
  unfold pipelineBasis; rfl

private lemma isPrimalFeasible_pipeline_iff (b : Fin 2 → ℝ) (x : Fin 5 → ℝ) :
    LinearProgramming.IsPrimalFeasible pipelineMatrix b x ↔
      x 0 + 2 * x 2 + x 3 = b 0 ∧
        x 1 + 13 / 10 * x 2 + 2 / 5 * x 4 = b 1 ∧ ∀ i, 0 ≤ x i := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨heq, hnn⟩ ↦ ⟨?_, ?_, hnn⟩, fun ⟨h0, h1, hnn⟩ ↦ ⟨?_, hnn⟩⟩
  · have r0 := congrFun heq 0
    simp only [pipelineMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at r0
    dsimp at r0; linarith
  · have r1 := congrFun heq 1
    simp only [pipelineMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at r1
    dsimp at r1; linarith
  · ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      (simp only [pipelineMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; dsimp;
        linarith)

private lemma pipelineBasis_basicSol (b : Fin 2 → ℝ) :
    pipelineBasis.basicSol b = ![b 0, b 1, 0, 0, 0] := by
  symm
  refine pipelineBasis.eq_basicSol_of_mulVec_eq ?_ fun i hi ↦ ?_
  · ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      (simp only [pipelineMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; dsimp; ring)
  · rw [pipelineBasis_carrier] at hi
    fin_cases i
    · exact (hi (by decide)).elim
    · exact (hi (by decide)).elim
    · rfl
    · rfl
    · rfl

private lemma pipelineBasis_tableauRowVec_zero :
    pipelineBasis.tableauRowVec 0 = ![1, 0, 2, 1, 0] := by
  have hjB : (0 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have h1B : (1 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have h0 := pipelineBasis.tableauRowVec_self hjB
  have h1 : pipelineBasis.tableauRowVec 0 1 = 0 :=
    pipelineBasis.tableauRowVec_of_mem_of_ne hjB h1B (by decide)
  have hd2 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![2, 13 / 10])
    (x := ![0, 0, 1, 0, 0]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  have hd3 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![1, 0])
    (x := ![0, 0, 0, 1, 0]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  have hd4 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![0, 2 / 5])
    (x := ![0, 0, 0, 0, 1]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  rw [pipelineBasis_basicSol] at hd2 hd3 hd4
  simp only [dotProduct, Fin.sum_univ_five] at hd2 hd3 hd4
  ext i; fin_cases i <;> [exact h0; exact h1; (dsimp at hd2 ⊢; linarith);
    (dsimp at hd3 ⊢; linarith); (dsimp at hd4 ⊢; linarith)]

private lemma pipelineBasis_tableauRowVec_one :
    pipelineBasis.tableauRowVec 1 = ![0, 1, 13 / 10, 0, 2 / 5] := by
  have hjB : (1 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have h0B : (0 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have h1 := pipelineBasis.tableauRowVec_self hjB
  have h0 : pipelineBasis.tableauRowVec 1 0 = 0 :=
    pipelineBasis.tableauRowVec_of_mem_of_ne hjB h0B (by decide)
  have hd2 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![2, 13 / 10])
    (x := ![0, 0, 1, 0, 0]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  have hd3 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![1, 0])
    (x := ![0, 0, 0, 1, 0]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  have hd4 := pipelineBasis.tableauRowVec_dotProduct_eq_basicSol (b := ![0, 2 / 5])
    (x := ![0, 0, 0, 0, 1]) ((isPrimalFeasible_pipeline_iff _ _).mpr
      ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩).1 hjB
  rw [pipelineBasis_basicSol] at hd2 hd3 hd4
  simp only [dotProduct, Fin.sum_univ_five] at hd2 hd3 hd4
  ext i; fin_cases i <;> [exact h0; exact h1; (dsimp at hd2 ⊢; linarith);
    (dsimp at hd3 ⊢; linarith); (dsimp at hd4 ⊢; linarith)]

private lemma fract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
  Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

private lemma fract_three_quarters : Int.fract (3 / 4 : ℝ) = 3 / 4 :=
  Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

private lemma cutEfficacy_pipeline_row_zero_round_one :
    cutEfficacy (-gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 0)
      (pipelineBasis.basicSol pipelineRhs 0)) (-1) (pipelineBasis.basicSol pipelineRhs) =
        1 / 2 := by
  have hjB : (0 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have hjJ : (0 : Fin 5) ∈ pipelineIntVars := by simp [pipelineIntVars_def]
  rw [pipelineBasis.cutEfficacy_neg_gmiCutVec_basicSol pipelineRhs hjB hjJ]
  have hvec : gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 0)
      (pipelineBasis.basicSol pipelineRhs 0) = ![0, 0, 0, 2, 0] := by
    rw [pipelineBasis_tableauRowVec_zero, pipelineBasis_basicSol, pipelineRhs_def]
    ext i; fin_cases i
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [pipelineIntVars_def])
        (z := 1) (by norm_num)
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [pipelineIntVars_def])
        (z := 2) (by norm_num)
    · rw [gmiCutVec_apply, gmiCoeff_of_notMem_of_nonneg (by simp [pipelineIntVars_def])
        (by norm_num)]; dsimp; rw [fract_half]; norm_num
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
  have hnorm : ‖WithLp.toLp 2 (![0, 0, 0, 2, 0] : Fin 5 → ℝ)‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_five]
  rw [hvec, hnorm]

private lemma cutEfficacy_pipeline_row_zero_round_two :
    cutEfficacy (-gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 0)
      (pipelineBasis.basicSol pipelineRhsRoundTwo 0)) (-1)
        (pipelineBasis.basicSol pipelineRhsRoundTwo) = 3 / 4 := by
  have hjB : (0 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have hjJ : (0 : Fin 5) ∈ pipelineIntVars := by simp [pipelineIntVars_def]
  rw [pipelineBasis.cutEfficacy_neg_gmiCutVec_basicSol pipelineRhsRoundTwo hjB hjJ]
  have hvec : gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 0)
      (pipelineBasis.basicSol pipelineRhsRoundTwo 0) = ![0, 0, 0, 4 / 3, 0] := by
    rw [pipelineBasis_tableauRowVec_zero, pipelineBasis_basicSol, pipelineRhsRoundTwo_def]
    ext i; fin_cases i
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [pipelineIntVars_def])
        (z := 1) (by norm_num)
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [pipelineIntVars_def])
        (z := 2) (by norm_num)
    · rw [gmiCutVec_apply, gmiCoeff_of_notMem_of_nonneg (by simp [pipelineIntVars_def])
        (by norm_num)]; dsimp; rw [fract_three_quarters]; norm_num
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
  have hnorm : ‖WithLp.toLp 2 (![0, 0, 0, 4 / 3, 0] : Fin 5 → ℝ)‖ = 4 / 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_five]
  rw [hvec, hnorm]; norm_num

private lemma cutEfficacy_pipeline_row_one (b : Fin 2 → ℝ) (hb1 : b 1 = 1 / 2) :
    cutEfficacy (-gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 1)
      (pipelineBasis.basicSol b 1)) (-1) (pipelineBasis.basicSol b) = 1 := by
  have hjB : (1 : Fin 5) ∈ pipelineBasis.carrier := by rw [pipelineBasis_carrier]; decide
  have hjJ : (1 : Fin 5) ∈ pipelineIntVars := by simp [pipelineIntVars_def]
  rw [pipelineBasis.cutEfficacy_neg_gmiCutVec_basicSol b hjB hjJ]
  have hf13 : Int.fract (13 / 10 : ℝ) = 3 / 10 := by
    rw [show (13 / 10 : ℝ) = 3 / 10 + (1 : ℤ) by norm_num, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hvec : gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec 1)
      (pipelineBasis.basicSol b 1) = ![0, 0, 3 / 5, 0, 4 / 5] := by
    rw [pipelineBasis_tableauRowVec_one, pipelineBasis_basicSol, hb1]
    ext i; fin_cases i
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [pipelineIntVars_def])
        (z := 1) (by norm_num)
    · rw [gmiCutVec_apply, gmiCoeff_of_mem_of_le (by simp [pipelineIntVars_def])
        (by dsimp; rw [hf13, fract_half]; norm_num)]
      dsimp; rw [hf13, fract_half]; norm_num
    · rw [gmiCutVec_apply]; exact gmiCoeff_eq_zero_of_eq_zero rfl
    · rw [gmiCutVec_apply, gmiCoeff_of_notMem_of_nonneg (by simp [pipelineIntVars_def])
        (by norm_num)]; dsimp; rw [fract_half]; norm_num
  have hnorm : ‖WithLp.toLp 2 (![0, 0, 3 / 5, 0, 4 / 5] : Fin 5 → ℝ)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_five]
  rw [hvec, hnorm]; norm_num

private lemma branchingCandidates_pipeline_of_fract_pos (b : Fin 2 → ℝ)
    (hb0 : 0 < Int.fract (b 0)) (hb1 : 0 < Int.fract (b 1)) :
    branchingCandidates pipelineBasis pipelineIntVars b = {0, 1} := by
  ext j
  rw [mem_branchingCandidates_iff, pipelineBasis_carrier, pipelineBasis_basicSol]
  fin_cases j
  · simp [pipelineIntVars_def, hb0]
  · simp [pipelineIntVars_def, hb1]
  · simp [pipelineIntVars_def]
  · simp [pipelineIntVars_def]
  · simp [pipelineIntVars_def]

/-- The fractional basic integer branching candidates of `pipelineBasis` at `pipelineRhs`
are precisely `{0, 1}` (since `2 ∈ pipelineIntVars` is non-basic with integral value `0`). -/
theorem branchingCandidates_pipelineRhs :
    branchingCandidates pipelineBasis pipelineIntVars pipelineRhs = {0, 1} := by
  refine branchingCandidates_pipeline_of_fract_pos pipelineRhs ?_ ?_ <;>
    (rw [pipelineRhs_def]; dsimp; rw [fract_half]; norm_num)

/-- The fractional basic integer branching candidates of `pipelineBasis` at
`pipelineRhsRoundTwo` are precisely `{0, 1}`. -/
theorem branchingCandidates_pipelineRhsRoundTwo :
    branchingCandidates pipelineBasis pipelineIntVars pipelineRhsRoundTwo = {0, 1} := by
  refine branchingCandidates_pipeline_of_fract_pos pipelineRhsRoundTwo ?_ ?_
  · rw [pipelineRhsRoundTwo_def]; dsimp; rw [fract_three_quarters]; norm_num
  · rw [pipelineRhsRoundTwo_def]; dsimp; rw [fract_half]; norm_num

private lemma obs_ofTableauCuts_eq_ofSimplexBasis (b : Fin 2 → ℝ)
    (hcand_eq : branchingCandidates pipelineBasis pipelineIntVars b = {0, 1})
    (hCand : (branchingCandidates pipelineBasis pipelineIntVars b).Nonempty) :
    SeparationRoundObs.ofTableauCuts ({0, 1} : Finset (Fin 5)) ⟨0, by decide⟩
        (fun j ↦ -gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec j)
          (pipelineBasis.basicSol b j))
        (fun _ ↦ -1) (pipelineBasis.basicSol b) =
      SeparationRoundObs.ofSimplexBasis pipelineBasis pipelineIntVars b hCand := by
  rw [SeparationRoundObs.ofSimplexBasis_eq_ofTableauCuts]
  revert hCand
  rw [hcand_eq]
  intro hCand
  rfl

/-- Joint end-to-end non-vacuity theorem on `(pipelineMatrix, pipelineRhs, pipelineIntVars)`
certifying simultaneously LP compactness, MILP feasibility, unique LP optimality with exact
fractional basic integer candidate set `branchingCandidates = {0, 1}` (and integral `x_2 = 0`),
all four cut-hierarchy memberships and strict weak-GMI dominance on both rows, two-round history
normalization and overwriting via `SeparationRoundObs.ofTableauCuts` (certified equal to
`SeparationRoundObs.ofSimplexBasis`), full root candidate initialisation (`initProportion = 1`),
unique `gmi-10^{-5}` tie-breaking, and strict preservation of margins exceeding `10^{-5}`. -/
theorem endToEndMilpPipeline :
    let P := {x | LinearProgramming.IsPrimalFeasible pipelineMatrix pipelineRhs x}
    let cands : Finset (Fin 5) := {0, 1}
    let hcands : cands.Nonempty := ⟨0, by decide⟩
    let cutVec (b : Fin 2 → ℝ) (i : Fin 5) :=
      -gmiCutVec pipelineIntVars (pipelineBasis.tableauRowVec i) (pipelineBasis.basicSol b i)
    let obs₁ := SeparationRoundObs.ofTableauCuts cands hcands (cutVec pipelineRhs) (fun _ ↦ -1)
      (pipelineBasis.basicSol pipelineRhs)
    let obs₂ := SeparationRoundObs.ofTableauCuts cands hcands (cutVec pipelineRhsRoundTwo)
      (fun _ ↦ -1) (pipelineBasis.basicSol pipelineRhsRoundTwo)
    let st := foldGMIHistory (1 / 100) [obs₁, obs₂]
    P.Nonempty ∧ IsCompact P ∧
      (milpStdFeasibleSet pipelineMatrix pipelineRhs pipelineIntVars).Nonempty ∧
      LinearProgramming.IsPrimalOptimal pipelineMatrix pipelineRhs pipelineObj
        (pipelineBasis.basicSol pipelineRhs) ∧
      branchingCandidates pipelineBasis pipelineIntVars pipelineRhs = cands ∧
      (2 : Fin 5) ∈ pipelineIntVars ∧
      Int.fract (pipelineBasis.basicSol pipelineRhs 2) = 0 ∧
      obs₁ = SeparationRoundObs.ofSimplexBasis pipelineBasis pipelineIntVars pipelineRhs
        (by rw [branchingCandidates_pipelineRhs]; exact hcands) ∧
      branchingCandidates pipelineBasis pipelineIntVars pipelineRhsRoundTwo = cands ∧
      obs₂ = SeparationRoundObs.ofSimplexBasis pipelineBasis pipelineIntVars pipelineRhsRoundTwo
        (by rw [branchingCandidates_pipelineRhsRoundTwo]; exact hcands) ∧
      (∀ j ∈ cands, j ∈ pipelineBasis.carrier ∧ j ∈ pipelineIntVars ∧
        0 < Int.fract (pipelineBasis.basicSol pipelineRhs j) ∧
        IsSplitCut P pipelineIntVars (cutVec pipelineRhs j) (-1) ∧
        IsIntersectionCut pipelineMatrix pipelineRhs pipelineIntVars (cutVec pipelineRhs j) (-1) ∧
        IsDisjunctiveCut P pipelineIntVars (cutVec pipelineRhs j) (-1) ∧
        IsClassicalCut P pipelineIntVars (cutVec pipelineRhs j) (-1) ∧
        cutEfficacy (-gmiCutVec ({j} : Set (Fin 5)) (pipelineBasis.tableauRowVec j)
            (pipelineBasis.basicSol pipelineRhs j)) (-1) (pipelineBasis.basicSol pipelineRhs) <
          cutEfficacy (cutVec pipelineRhs j) (-1) (pipelineBasis.basicSol pipelineRhs)) ∧
      st.IsNormalized ∧
      st.lastNormEff 0 = 3 / 4 ∧ st.lastNormEff 1 = 1 ∧
      initProportion cands st.initialized = 1 ∧
      (∀ hybScore : Fin 5 → ℝ, hybScore 0 = hybScore 1 →
        IsAugmentedHybridChoice cands (gmiHybridWeight 5) hybScore st 1 ∧
          ¬ IsAugmentedHybridChoice cands (gmiHybridWeight 5) hybScore st 0) ∧
      (∀ hybScore : Fin 5 → ℝ, gmiHybridWeight 5 < hybScore 0 - hybScore 1 →
        IsAugmentedHybridChoice cands (gmiHybridWeight 5) hybScore st 0) := by
  intro P cands hcands cutVec obs₁ obs₂ st
  have hsol₁ : pipelineBasis.basicSol pipelineRhs = ![1 / 2, 1 / 2, 0, 0, 0] := by
    rw [pipelineBasis_basicSol, pipelineRhs_def]; ext i; fin_cases i <;> rfl
  have hfeas_sol₁ : LinearProgramming.IsPrimalFeasible pipelineMatrix pipelineRhs
      (pipelineBasis.basicSol pipelineRhs) := by
    rw [hsol₁, isPrimalFeasible_pipeline_iff, pipelineRhs_def]
    exact ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hmilp_ne : (milpStdFeasibleSet pipelineMatrix pipelineRhs pipelineIntVars).Nonempty := by
    refine ⟨![0, 0, 0, 1 / 2, 5 / 4], mem_milpStdFeasibleSet_iff.mpr ⟨?_, ?_⟩⟩
    · rw [isPrimalFeasible_pipeline_iff, pipelineRhs_def]
      exact ⟨by norm_num, by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
    · rw [mem_mixedIntPoints_iff]; intro i hi
      rcases (by simpa [pipelineIntVars_def] using hi : i = 0 ∨ i = 1 ∨ i = 2) with
        rfl | rfl | rfl <;> exact ⟨0, by norm_num⟩
  have hcompact : IsCompact P := by
    refine (isCompact_Icc (a := (0 : Fin 5 → ℝ)) (b := fun _ ↦ 2)).of_isClosed_subset
      (isConvexPolyhedron_setOf_isPrimalFeasible pipelineMatrix pipelineRhs).isClosed ?_
    intro x hx
    rcases (isPrimalFeasible_pipeline_iff pipelineRhs x).mp hx with ⟨hr0, hr1, hnn⟩
    rw [pipelineRhs_def] at hr0 hr1
    refine ⟨hnn, fun i ↦ ?_⟩
    fin_cases i <;> (dsimp at hr0 hr1 ⊢; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4])
  have hopt : LinearProgramming.IsPrimalOptimal pipelineMatrix pipelineRhs pipelineObj
      (pipelineBasis.basicSol pipelineRhs) := by
    rw [LinearProgramming.isPrimalOptimal_iff]
    refine ⟨hfeas_sol₁, fun x hx ↦ ?_⟩
    rcases (isPrimalFeasible_pipeline_iff pipelineRhs x).mp hx with ⟨hr0, hr1, hnn⟩
    rw [pipelineRhs_def] at hr0 hr1
    rw [hsol₁]
    simp only [pipelineObj_def, dotProduct, Fin.sum_univ_five]
    dsimp at hr0 hr1 ⊢
    linarith [hnn 2, hnn 3, hnn 4]
  have heff₁_0 : obs₁.rawEff 0 = 1 / 2 := by
    dsimp only [obs₁]; rw [SeparationRoundObs.ofTableauCuts_def]
    exact cutEfficacy_pipeline_row_zero_round_one
  have heff₁_1 : obs₁.rawEff 1 = 1 := by
    dsimp only [obs₁]; rw [SeparationRoundObs.ofTableauCuts_def]
    exact cutEfficacy_pipeline_row_one pipelineRhs (by rw [pipelineRhs_def]; rfl)
  have heff₂_0 : obs₂.rawEff 0 = 3 / 4 := by
    dsimp only [obs₂]; rw [SeparationRoundObs.ofTableauCuts_def]
    exact cutEfficacy_pipeline_row_zero_round_two
  have heff₂_1 : obs₂.rawEff 1 = 1 := by
    dsimp only [obs₂]; rw [SeparationRoundObs.ofTableauCuts_def]
    exact cutEfficacy_pipeline_row_one pipelineRhsRoundTwo (by rw [pipelineRhsRoundTwo_def]; rfl)
  have hmax₁ : obs₁.roundMaxEff = 1 := by
    have hdef : obs₁.roundMaxEff = cands.sup' hcands obs₁.rawEff := by
      dsimp only [obs₁]; rw [SeparationRoundObs.ofTableauCuts_def]
    rw [hdef]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i hi
      rcases (by simpa [cands] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> linarith
    · exact heff₁_1 ▸ Finset.le_sup' obs₁.rawEff (by decide : (1 : Fin 5) ∈ cands)
  have hmax₂ : obs₂.roundMaxEff = 1 := by
    have hdef : obs₂.roundMaxEff = cands.sup' hcands obs₂.rawEff := by
      dsimp only [obs₂]; rw [SeparationRoundObs.ofTableauCuts_def]
    rw [hdef]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i hi
      rcases (by simpa [cands] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> linarith
    · exact heff₂_1 ▸ Finset.le_sup' obs₂.rawEff (by decide : (1 : Fin 5) ∈ cands)
  have hact₂ : obs₂.activeBasicFrac = (cands : Set (Fin 5)) := by
    dsimp only [obs₂]; rw [SeparationRoundObs.ofTableauCuts_def]
  have hq₂_0 : (0 : Fin 5) ∈ obs₂.qualifiesSet (1 / 100) := by
    rw [SeparationRoundObs.mem_qualifiesSet_iff, hact₂, heff₂_0, hmax₂]
    exact ⟨Finset.mem_coe.mpr (by decide : (0 : Fin 5) ∈ cands), by norm_num, by norm_num⟩
  have hq₂_1 : (1 : Fin 5) ∈ obs₂.qualifiesSet (1 / 100) := by
    rw [SeparationRoundObs.mem_qualifiesSet_iff, hact₂, heff₂_1, hmax₂]
    exact ⟨Finset.mem_coe.mpr (by decide : (1 : Fin 5) ∈ cands), by norm_num, by norm_num⟩
  have hst_norm : st.IsNormalized := by
    refine isNormalized_foldGMIHistory (by norm_num) [obs₁, obs₂] ?_
    intro obs hobs i hi _
    rcases List.mem_cons.mp hobs with rfl | hobs
    · exact SeparationRoundObs.rawEff_le_roundMaxEff_ofTableauCuts _ _ _ _ _ hi
    · rcases List.mem_singleton.mp hobs with rfl
      exact SeparationRoundObs.rawEff_le_roundMaxEff_ofTableauCuts _ _ _ _ _ hi
  have hst_0 : st.lastNormEff 0 = 3 / 4 := by
    have heq : [obs₁, obs₂] = [obs₁] ++ obs₂ :: [] := rfl
    change (foldGMIHistory (1 / 100) [obs₁, obs₂]).lastNormEff 0 = 3 / 4
    rw [heq, lastNormEff_foldGMIHistory_append_cons [obs₁] [] obs₂ hq₂_0 (by simp),
      heff₂_0, hmax₂, normalizedCutEfficacy_def]
    norm_num
  have hst_1 : st.lastNormEff 1 = 1 := by
    have heq : [obs₁, obs₂] = [obs₁] ++ obs₂ :: [] := rfl
    change (foldGMIHistory (1 / 100) [obs₁, obs₂]).lastNormEff 1 = 1
    rw [heq, lastNormEff_foldGMIHistory_append_cons [obs₁] [] obs₂ hq₂_1 (by simp),
      heff₂_1, hmax₂, normalizedCutEfficacy_def]
    norm_num
  refine ⟨⟨pipelineBasis.basicSol pipelineRhs, hfeas_sol₁⟩, hcompact, hmilp_ne, hopt,
    branchingCandidates_pipelineRhs, by simp [pipelineIntVars_def],
    by rw [hsol₁]; dsimp; norm_num,
    obs_ofTableauCuts_eq_ofSimplexBasis pipelineRhs branchingCandidates_pipelineRhs _,
    branchingCandidates_pipelineRhsRoundTwo,
    obs_ofTableauCuts_eq_ofSimplexBasis pipelineRhsRoundTwo
      branchingCandidates_pipelineRhsRoundTwo _,
    fun j hj ↦ ?_, hst_norm, hst_0, hst_1, ?_, ?_, ?_⟩
  · have hjB : j ∈ pipelineBasis.carrier := by
      rw [pipelineBasis_carrier]
      rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    have hjJ : j ∈ pipelineIntVars := by
      rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [pipelineIntVars_def]
    have hfrac : 0 < Int.fract (pipelineBasis.basicSol pipelineRhs j) := by
      rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
        (rw [hsol₁]; dsimp; rw [fract_half]; norm_num)
    refine ⟨hjB, hjJ, hfrac,
      pipelineBasis.isSplitCut_neg_gmiCutVec_tableauRowVec hfeas_sol₁ hjB hjJ hfrac,
      pipelineBasis.isIntersectionCut_neg_gmiCutVec_tableauRowVec hfeas_sol₁ hjB hjJ hfrac,
      pipelineBasis.isDisjunctiveCut_neg_gmiCutVec_tableauRowVec hfeas_sol₁ hjB hjJ hfrac,
      pipelineBasis.isClassicalCut_neg_gmiCutVec_tableauRowVec hfeas_sol₁ hjB hjJ hfrac, ?_⟩
    have h2notB : (2 : Fin 5) ∉ pipelineBasis.carrier := by
      rw [pipelineBasis_carrier]; decide
    refine pipelineBasis.cutEfficacy_weakGmi_lt_gmi_basicSol_of_mem_diff (i := 2) hmilp_ne hjB
      hjJ hfrac h2notB (by simp [pipelineIntVars_def]) ?_
    have htab2 : pipelineBasis.tableauCoeff j 2 = pipelineBasis.tableauRowVec j 2 :=
      (pipelineBasis.tableauRowVec_of_notMem hjB h2notB).symm
    rw [htab2]
    rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl
    · rw [pipelineBasis_tableauRowVec_zero, hsol₁]; dsimp; rw [fract_half]; norm_num
    · rw [pipelineBasis_tableauRowVec_one, hsol₁]; dsimp; rw [fract_half]; norm_num
  · refine initProportion_eq_one_of_subset hcands fun i hi ↦ ?_
    rw [mem_initialized_foldGMIHistory_iff]
    rcases (by simpa [cands] using Finset.mem_coe.mp hi : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨obs₂, by simp, SeparationRoundObs.mem_qualifiesSet_iff.mp hq₂_0⟩
    · exact ⟨obs₂, by simp, SeparationRoundObs.mem_qualifiesSet_iff.mp hq₂_1⟩
  · intro hybScore htie
    have hlt : augmentedHybridScore (gmiHybridWeight 5) hybScore st 0 <
        augmentedHybridScore (gmiHybridWeight 5) hybScore st 1 :=
      (augmentedHybridScore_lt_iff_of_eq (gmiHybridWeight_pos 5) htie).mpr
        (by rw [hst_0, hst_1]; norm_num)
    refine ⟨isAugmentedHybridChoice_iff.mpr ⟨by decide, fun j hj ↦ ?_⟩, fun h0 ↦
      not_lt_of_ge ((isAugmentedHybridChoice_iff.mp h0).2 1 (by decide)) hlt⟩
    rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
      [exact hlt.le; exact le_rfl]
  · intro hybScore hmargin
    have hlt : augmentedHybridScore (gmiHybridWeight 5) hybScore st 1 <
        augmentedHybridScore (gmiHybridWeight 5) hybScore st 0 :=
      augmentedHybridScore_lt_of_margin (gmiHybridWeight_pos 5).le hst_norm hmargin
    refine isAugmentedHybridChoice_iff.mpr ⟨by decide, fun j hj ↦ ?_⟩
    rcases (by simpa [cands] using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
      [exact le_rfl; exact hlt.le]

end EndToEndPipeline

end Papers.arxiv_2306_06050
