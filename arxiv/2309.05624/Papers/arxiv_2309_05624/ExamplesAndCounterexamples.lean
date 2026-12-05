module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Romina Omidi, "An exact
   algorithm for linear optimization problem subject to max-product fuzzy relational
   inequalities with fuzzy constraints", arXiv:2309.05624, https://arxiv.org/abs/2309.05624v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2309_05624.FuzzyDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmarks, Super-Optima, and Disproofs of Statement Discrepancies

This module constructs concrete rational intended-domain instances of max-product fuzzy relational
inequalities with fuzzy constraints (`arXiv:2309.05624v1`), proves exact closed-form crisp and
linearized fuzzy optimal solutions, verifies the first test problem from the appendix, and provides
compiling counterexamples on genuine fuzzy data for each statement discrepancy documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2309_05624.benchmarkMatrix`, `Papers.arxiv_2309_05624.benchmarkRhs`,
  `Papers.arxiv_2309_05624.benchmarkTol`, `Papers.arxiv_2309_05624.benchmarkCost`,
  `Papers.arxiv_2309_05624.benchmarkSuperOpt`: closed-form $2 \times 3$ rational benchmark.
- `Papers.arxiv_2309_05624.crispOptSol_benchmark`,
  `Papers.arxiv_2309_05624.isLinearizedOptimal_benchmarkSuperOpt`,
  `Papers.arxiv_2309_05624.active_balance_benchmarkSuperOpt`,
  `Papers.arxiv_2309_05624.isSuperOptimum_benchmarkSuperOpt`: exact crisp solution, global LP
  optimality, active membership balance, and super-optimality on the $2 \times 3$ benchmark.
- `Papers.arxiv_2309_05624.appendixA1Matrix`, `Papers.arxiv_2309_05624.appendixA1Rhs`,
  `Papers.arxiv_2309_05624.appendixA1Tol`, `Papers.arxiv_2309_05624.appendixA1Cost`,
  `Papers.arxiv_2309_05624.appendixA1SuperOpt`,
  `Papers.arxiv_2309_05624.crispOptSol_appendixA1`,
  `Papers.arxiv_2309_05624.isSuperOptimum_appendixA1SuperOpt`: exact data, closed-form crisp
  optimum, and verified super-optimum ($\mu_T > 0.99$) for Test Problem A.1.
- `Papers.arxiv_2309_05624.crispFeasibleSet_ne_typoUpperBound_box`,
  `Papers.arxiv_2309_05624.not_isMinOn_typoCrispOptSol`,
  `Papers.arxiv_2309_05624.objScaledRow_ne_lambdaRow_benchmark`,
  `Papers.arxiv_2309_05624.maxLambdaObj_disagrees_on_benchmark`,
  `Papers.arxiv_2309_05624.not_strictAnti_lambdaEntry_firstSimplified`,
  `Papers.arxiv_2309_05624.activeNegCols_benchmark_highRhs_empty`,
  `Papers.arxiv_2309_05624.lambdaRow_ne_activeNegCols_lambdaEntry`,
  `Papers.arxiv_2309_05624.not_eq_one_benchmarkSuperOpt_posCost`,
  `Papers.arxiv_2309_05624.resetCrispEntry_zeroCost_not_isMaxOn`: compiling disproofs of literal
  source typos on genuine fuzzy problem data.

## Source correspondence

- Section 5 and Section 5.1 (`paper.tex:299-342`):
  `benchmarkMatrix`, `benchmarkRhs`, `benchmarkTol`, `benchmarkCost`, `benchmarkSuperOpt`,
  `isLinearizedOptimal_benchmarkSuperOpt`, `active_balance_benchmarkSuperOpt`,
  `isSuperOptimum_benchmarkSuperOpt`.
- Section 5.1 Tables 1–2 and Appendix A Test Problem A.1 (`paper.tex:316, 350, 667-688`):
  `appendixA1Matrix`, `appendixA1Rhs`, `appendixA1Tol`, `appendixA1Cost`, `appendixA1SuperOpt`,
  `crispOptSol_appendixA1`, `totalMembership_appendixA1SuperOpt_gt`,
  `isSuperOptimum_appendixA1SuperOpt`.

## Formalization Notes

- Definition 1(a) (`paper.tex:115`) and Theorem 1(b) Eq. (3) (`paper.tex:122`):
  `crispFeasibleSet_ne_typoUpperBound_box`, `not_isMinOn_typoCrispOptSol`.
- Equation (10) (`paper.tex:197`) and Definition 4 (`paper.tex:229`):
  `objScaledRow_ne_lambdaRow_benchmark`, `maxLambdaObj_disagrees_on_benchmark`.
- Corollary 1 (`paper.tex:232`), Theorem 4 (`paper.tex:279`), and Corollary 3(a,b)
  (`paper.tex:291`): `not_strictAnti_lambdaEntry_firstSimplified`,
  `activeNegCols_benchmark_highRhs_empty`, `lambdaRow_ne_activeNegCols_lambdaEntry`,
  `not_eq_one_benchmarkSuperOpt_posCost`, `resetCrispEntry_zeroCost_not_isMaxOn`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05624

/-! ### Internal evaluation helpers -/

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma dotProduct_fin3 (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change u 0 * v 0 + (u 1 * v 1 + u 2 * v 2) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  ring

private lemma dotProduct_fin6 (u v : Fin 6 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + (u 3 * v 3 + (u 4 * v 4 + u 5 * v 5)))) =
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5
  ring

private lemma totalMembership_crispOptSol_half {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {b : I → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (c : J → ℝ) :
    totalMembership A b (fun _ ↦ 1 / 10) c (1 / 2) (1 / 10) (crispOptSol A b c) = 1 / 2 := by
  have hfeas := (mem_crispFeasibleSet_iff.mp (crispOptSol_mem_crispFeasibleSet hA hb c)).2
  have hcm : ∀ i, constraintMembership A b (fun _ ↦ 1 / 10) i (crispOptSol A b c) = 1 := by
    intro i
    rw [constraintMembership_def, rampMembership_of_le (hfeas i)]
  have hfm : feasibilityMembership A b (fun _ ↦ 1 / 10) (crispOptSol A b c) = 1 := by
    apply le_antisymm
    · obtain ⟨i₀⟩ := ‹Nonempty I›
      exact le_trans (feasibilityMembership_le A b (fun _ ↦ 1 / 10) (crispOptSol A b c) i₀)
        (le_of_eq (hcm i₀))
    · rw [le_feasibilityMembership_iff]
      intro i
      exact le_of_eq (hcm i).symm
  have hom : objMembership A b c (1 / 2) (1 / 10) (crispOptSol A b c) = 1 / 2 := by
    rw [objMembership_def, bestTargetObj_def]
    rw [rampMembership_of_gt_of_le (by linarith) (by linarith)]
    ring
  rw [totalMembership_def, hom, hfm]
  norm_num

private lemma isLinearizedFeasible_bigLambda {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    {x : J → ℝ} (hd : ∀ i, 0 < d i) (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    IsLinearizedFeasible A b d c v d₀ x (bigLambda A b d c v d₀ x) := by
  rw [isLinearizedFeasible_iff]
  refine ⟨hx, fun i j ↦ ?_, ?_⟩
  · have hrow := bigLambda_le_lambdaRow A b d c v d₀ x i
    rw [lambdaRow_def] at hrow
    have hpos : 0 ≤ constraintInvTol d i := by
      rw [constraintInvTol_def]
      exact div_nonneg zero_le_one (le_of_lt (hd i))
    have hmul := mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A x i j) hpos
    linarith
  · have h0 := bigLambda_le_lambda0 A b d c v d₀ x
    rw [lambda0_def] at h0
    linarith

/-! ### Part 1: Closed-form $2 \times 3$ intended-domain benchmark -/

/-- Fuzzy relational matrix of the $2 \times 3$ rational benchmark instance with entries in
$(0, 1)$. -/
noncomputable def benchmarkMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun
    | 0 => ![4 / 5, 1 / 5, 1 / 2]
    | 1 => ![9 / 10, 3 / 10, 4 / 5]

/-- Right-hand side vector $b = (2/5, 9/25)$ of the $2 \times 3$ benchmark instance. -/
noncomputable def benchmarkRhs : Fin 2 → ℝ := ![2 / 5, 9 / 25]

/-- Uniform constraint violation tolerance vector $d = (1/10, 1/10)$ of the $2 \times 3$
benchmark instance. -/
noncomputable def benchmarkTol : Fin 2 → ℝ := fun _ ↦ 1 / 10

/-- Linear objective cost vector $c = (-2, -1, 3)$ of the $2 \times 3$ benchmark instance. -/
def benchmarkCost : Fin 3 → ℝ := ![-2, -1, 3]

/-- Closed-form global optimal solution $x^{**} = (121/290, 1, 0)$ of the linearized fuzzy
optimization problem on the $2 \times 3$ benchmark instance. -/
noncomputable def benchmarkSuperOpt : Fin 3 → ℝ := ![121 / 290, 1, 0]

/-- All entries of `benchmarkMatrix` lie in $[0, 1]$. -/
theorem isFuzzyMatrix_benchmarkMatrix : IsFuzzyMatrix benchmarkMatrix := by
  rw [isFuzzyMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [benchmarkMatrix]

/-- All entries of `benchmarkRhs` lie in $[0, 1]$. -/
theorem isFuzzyVec_benchmarkRhs : IsFuzzyVec benchmarkRhs := by
  rw [isFuzzyVec_iff]
  intro i
  fin_cases i <;> norm_num [benchmarkRhs]

/-- The first simplification rule resets entry $(0, 0)$ of `benchmarkMatrix` to $0$ while
preserving entry $(1, 0) = 9/10$. -/
theorem firstSimplifiedMatrix_benchmark_entries :
    firstSimplifiedMatrix benchmarkMatrix benchmarkRhs 0 0 = 0 ∧
      firstSimplifiedMatrix benchmarkMatrix benchmarkRhs 1 0 = 9 / 10 ∧
      firstSimplifiedMatrix benchmarkMatrix benchmarkRhs ≠ benchmarkMatrix := by
  have h00 : firstSimplifiedMatrix benchmarkMatrix benchmarkRhs 0 0 = 0 := by
    apply firstSimplifiedMatrix_apply_eq_zero
    exact ⟨1, by norm_num [benchmarkMatrix, benchmarkRhs]⟩
  have h10 : firstSimplifiedMatrix benchmarkMatrix benchmarkRhs 1 0 = 9 / 10 := by
    have hself : firstSimplifiedMatrix benchmarkMatrix benchmarkRhs 1 0 = benchmarkMatrix 1 0 := by
      apply firstSimplifiedMatrix_apply_eq_self
      rintro ⟨k, _, _, hlt⟩
      fin_cases k <;> norm_num [benchmarkMatrix, benchmarkRhs] at hlt
    rw [hself]
    norm_num [benchmarkMatrix]
  refine ⟨h00, h10, fun heq ↦ ?_⟩
  have hval := congr_fun (congr_fun heq 0) 0
  rw [h00] at hval
  norm_num [benchmarkMatrix] at hval

/-- The third simplification rule nontrivially modifies `benchmarkMatrix`. -/
theorem thirdSimplifiedMatrix_benchmark_ne :
    thirdSimplifiedMatrix benchmarkMatrix benchmarkRhs benchmarkCost ≠ benchmarkMatrix := by
  intro heq
  have h02 : thirdSimplifiedMatrix benchmarkMatrix benchmarkRhs benchmarkCost 0 2 = 0 := by
    apply thirdSimplifiedMatrix_of_notMem
    rw [mem_activeNegCols_iff]
    norm_num [benchmarkCost]
  have hval := congr_fun (congr_fun heq 0) 2
  rw [h02] at hval
  norm_num [benchmarkMatrix] at hval

/-- Closed-form crisp optimal solution $x^* = (2/5, 1, 0)$ of the $2 \times 3$ benchmark. -/
theorem crispOptSol_benchmark :
    crispOptSol benchmarkMatrix benchmarkRhs benchmarkCost = ![2 / 5, 1, 0] := by
  funext j
  fin_cases j
  · change crispOptSol benchmarkMatrix benchmarkRhs benchmarkCost 0 = ![2 / 5, 1, 0] 0
    have hc0 : benchmarkCost 0 < 0 := by norm_num [benchmarkCost]
    rw [crispOptSol_of_neg hc0]
    apply le_antisymm
    · have hdom : (1 : Fin 2) ∈ dominatingRows benchmarkMatrix benchmarkRhs 0 := by
        rw [mem_dominatingRows_iff]
        norm_num [benchmarkMatrix, benchmarkRhs]
      exact le_trans (maxSol_le_div_of_mem_dominatingRows hdom)
        (by norm_num [benchmarkMatrix, benchmarkRhs])
    · rw [le_maxSol_iff]
      refine ⟨by norm_num, fun i hi ↦ ?_⟩
      fin_cases i <;> norm_num [benchmarkMatrix, benchmarkRhs]
  · change crispOptSol benchmarkMatrix benchmarkRhs benchmarkCost 1 = ![2 / 5, 1, 0] 1
    have hc1 : benchmarkCost 1 < 0 := by norm_num [benchmarkCost]
    rw [crispOptSol_of_neg hc1]
    have hemp : dominatingRows benchmarkMatrix benchmarkRhs 1 = ∅ := by
      ext i
      rw [mem_dominatingRows_iff]
      fin_cases i <;> norm_num [benchmarkMatrix, benchmarkRhs]
    simpa using maxSol_eq_one_of_dominatingRows_empty hemp
  · exact crispOptSol_of_nonneg (by norm_num [benchmarkCost])

private lemma bestTargetObj_benchmark :
    bestTargetObj benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) = -37 / 20 := by
  rw [bestTargetObj_def, crispOptSol_benchmark, dotProduct_fin3]
  norm_num [benchmarkCost]

private lemma objBound_benchmark :
    objBound benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) = -35 / 2 := by
  rw [objBound_def, bestTargetObj_benchmark]
  norm_num

private lemma maxProdRow_benchmarkSuperOpt :
    maxProdRow benchmarkMatrix benchmarkSuperOpt 0 = 242 / 725 ∧
      maxProdRow benchmarkMatrix benchmarkSuperOpt 1 = 1089 / 2900 := by
  constructor
  · apply le_antisymm
    · rw [maxProdRow_le_iff]
      intro j
      fin_cases j <;> norm_num [benchmarkMatrix, benchmarkSuperOpt]
    · exact le_trans (by norm_num [benchmarkMatrix, benchmarkSuperOpt])
        (entry_mul_le_maxProdRow benchmarkMatrix benchmarkSuperOpt 0 0)
  · apply le_antisymm
    · rw [maxProdRow_le_iff]
      intro j
      fin_cases j <;> norm_num [benchmarkMatrix, benchmarkSuperOpt]
    · exact le_trans (by norm_num [benchmarkMatrix, benchmarkSuperOpt])
        (entry_mul_le_maxProdRow benchmarkMatrix benchmarkSuperOpt 1 0)

/-- The pair `(benchmarkSuperOpt, 49 / 58)` is a global optimal solution of the linearized
auxiliary optimization model on the $2 \times 3$ benchmark. -/
theorem isLinearizedOptimal_benchmarkSuperOpt :
    IsLinearizedOptimal benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10) benchmarkSuperOpt (49 / 58) := by
  rw [isLinearizedOptimal_iff]
  refine ⟨?_, fun x' lam' hfeas ↦ ?_⟩
  · rw [isLinearizedFeasible_iff]
    refine ⟨⟨?_, ?_⟩, fun i j ↦ ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [benchmarkSuperOpt]
    · intro j
      fin_cases j <;> norm_num [benchmarkSuperOpt]
    · rw [constraintInvTol_def, constraintBound_def]
      fin_cases i <;> fin_cases j <;>
        norm_num [benchmarkMatrix, benchmarkRhs, benchmarkTol, benchmarkSuperOpt]
    · rw [invTol_def, objBound_benchmark, dotProduct_fin3]
      norm_num [benchmarkCost, benchmarkSuperOpt]
  · rw [isLinearizedFeasible_iff] at hfeas
    rcases hfeas with ⟨⟨hx0, hx1⟩, hmat, hobj⟩
    have hrow10 := hmat 1 0
    rw [constraintInvTol_def, constraintBound_def] at hrow10
    norm_num [benchmarkMatrix, benchmarkRhs, benchmarkTol] at hrow10
    rw [invTol_def, objBound_benchmark, dotProduct_fin3] at hobj
    norm_num [benchmarkCost] at hobj
    have hx'1 : x' 1 ≤ 1 := hx1 1
    have hx'2 : 0 ≤ x' 2 := hx0 2
    linarith

private lemma bigLambda_benchmarkSuperOpt :
    bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10) benchmarkSuperOpt = 49 / 58 := by
  have hl0 : lambda0 benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10)
      benchmarkSuperOpt = 49 / 58 := by
    rw [lambda0_def, objBound_benchmark, invTol_def, dotProduct_fin3]
    norm_num [benchmarkCost, benchmarkSuperOpt]
  apply le_antisymm
  · exact le_trans (bigLambda_le_lambda0 _ _ _ _ _ _ _) (le_of_eq hl0)
  · rw [le_bigLambda_iff, hl0]
    refine ⟨le_rfl, fun i ↦ ?_⟩
    fin_cases i
    · change 49 / 58 ≤ lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 0 benchmarkSuperOpt
      rw [lambdaRow_def, constraintBound_def, constraintInvTol_def, maxProdRow_benchmarkSuperOpt.1]
      norm_num [benchmarkRhs, benchmarkTol]
    · change 49 / 58 ≤ lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 1 benchmarkSuperOpt
      rw [lambdaRow_def, constraintBound_def, constraintInvTol_def, maxProdRow_benchmarkSuperOpt.2]
      norm_num [benchmarkRhs, benchmarkTol]

/-- The point `benchmarkSuperOpt` globally maximizes `bigLambda` over $[0, 1]^3$. -/
theorem isMaxOn_bigLambda_benchmarkSuperOpt :
    IsMaxOn (bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost (1 / 2) (1 / 10))
      (Set.Icc (0 : Fin 3 → ℝ) 1) benchmarkSuperOpt := by
  rw [isMaxOn_iff, bigLambda_benchmarkSuperOpt]
  intro x hx
  have hfeas := isLinearizedFeasible_bigLambda (A := benchmarkMatrix) (b := benchmarkRhs)
    (d := benchmarkTol) (c := benchmarkCost) (v := 1 / 2) (d₀ := 1 / 10)
    (fun _ ↦ by norm_num [benchmarkTol]) hx
  exact (isLinearizedOptimal_iff.mp isLinearizedOptimal_benchmarkSuperOpt).2 x _ hfeas

/-- Active-balance identity at `benchmarkSuperOpt`: objective, feasibility, and total membership
all coincide at $49/58$. -/
theorem active_balance_benchmarkSuperOpt :
    objMembership benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10)
        benchmarkSuperOpt = 49 / 58 ∧
      feasibilityMembership benchmarkMatrix benchmarkRhs benchmarkTol
        benchmarkSuperOpt = 49 / 58 ∧
      totalMembership benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
        (1 / 2) (1 / 10) benchmarkSuperOpt = 49 / 58 := by
  have hom : objMembership benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10)
      benchmarkSuperOpt = 49 / 58 := by
    rw [objMembership_def, bestTargetObj_benchmark, dotProduct_fin3]
    rw [rampMembership_of_gt_of_le (by norm_num [benchmarkCost, benchmarkSuperOpt])
      (by norm_num [benchmarkCost, benchmarkSuperOpt])]
    norm_num [benchmarkCost, benchmarkSuperOpt]
  have hcm0 : constraintMembership benchmarkMatrix benchmarkRhs benchmarkTol 0
      benchmarkSuperOpt = 1 := by
    rw [constraintMembership_def, maxProdRow_benchmarkSuperOpt.1,
      rampMembership_of_le (by norm_num [benchmarkRhs])]
  have hcm1 : constraintMembership benchmarkMatrix benchmarkRhs benchmarkTol 1
      benchmarkSuperOpt = 49 / 58 := by
    rw [constraintMembership_def, maxProdRow_benchmarkSuperOpt.2]
    rw [rampMembership_of_gt_of_le (by norm_num [benchmarkRhs])
      (by norm_num [benchmarkRhs, benchmarkTol])]
    norm_num [benchmarkRhs, benchmarkTol]
  have hfm : feasibilityMembership benchmarkMatrix benchmarkRhs benchmarkTol
      benchmarkSuperOpt = 49 / 58 := by
    apply le_antisymm
    · exact le_trans (feasibilityMembership_le _ _ _ _ 1) (le_of_eq hcm1)
    · rw [le_feasibilityMembership_iff]
      intro i
      fin_cases i
      · change 49 / 58 ≤ constraintMembership benchmarkMatrix benchmarkRhs benchmarkTol 0
          benchmarkSuperOpt
        rw [hcm0]
        norm_num
      · exact le_of_eq hcm1.symm
  refine ⟨hom, hfm, ?_⟩
  rw [totalMembership_def, hom, hfm, min_self]

/-- The point `benchmarkSuperOpt` is a super-optimum with strictly smaller objective value inside
$[z_0, z_0 + d_0]$ and positive admissible crisp violation on the second row. -/
theorem isSuperOptimum_benchmarkSuperOpt :
    IsSuperOptimum benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
        (1 / 2) (1 / 10) benchmarkSuperOpt ∧
      benchmarkCost ⬝ᵥ benchmarkSuperOpt <
        benchmarkCost ⬝ᵥ crispOptSol benchmarkMatrix benchmarkRhs benchmarkCost ∧
      benchmarkCost ⬝ᵥ benchmarkSuperOpt ∈
        Set.Icc (bestTargetObj benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10))
          (bestTargetObj benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) + 1 / 10) ∧
      0 < crispViolation benchmarkMatrix benchmarkRhs benchmarkSuperOpt 1 ∧
      crispViolation benchmarkMatrix benchmarkRhs benchmarkSuperOpt 1 < 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have htol : benchmarkTol = fun _ ↦ 1 / 10 := rfl
    rw [isSuperOptimum_iff, active_balance_benchmarkSuperOpt.2.2, htol,
      totalMembership_crispOptSol_half isFuzzyMatrix_benchmarkMatrix
        isFuzzyVec_benchmarkRhs benchmarkCost]
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, by norm_num⟩
    · fin_cases j <;> norm_num [benchmarkSuperOpt]
    · fin_cases j <;> norm_num [benchmarkSuperOpt]
  · rw [crispOptSol_benchmark, dotProduct_fin3, dotProduct_fin3]
    norm_num [benchmarkCost, benchmarkSuperOpt]
  · rw [bestTargetObj_benchmark, dotProduct_fin3, Set.mem_Icc]
    norm_num [benchmarkCost, benchmarkSuperOpt]
  · rw [crispViolation_def, maxProdRow_benchmarkSuperOpt.2]
    norm_num [benchmarkRhs]
  · rw [crispViolation_def, maxProdRow_benchmarkSuperOpt.2]
    norm_num [benchmarkRhs]

/-! ### Part 2: Concrete $4 \times 6$ test problem from the appendix -/

/-- Exact $4 \times 6$ fuzzy relational matrix of the first appendix test problem. -/
noncomputable def appendixA1Matrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun
    | 0 => ![1359 / 10000, 8372 / 10000, 1439 / 10000, 8102 / 10000, 8317 / 10000, 801 / 10000]
    | 1 => ![866 / 10000, 1400 / 10000, 9757 / 10000, 1262 / 10000, 7061 / 10000, 8810 / 10000]
    | 2 => ![7325 / 10000, 336 / 10000, 3292 / 10000, 6075 / 10000, 6609 / 10000, 6825 / 10000]
    | 3 => ![8851 / 10000, 3458 / 10000, 6788 / 10000, 5612 / 10000, 8223 / 10000, 3284 / 10000]

/-- Exact right-hand side vector $b \in [0, 1]^4$ of the first appendix test problem. -/
noncomputable def appendixA1Rhs : Fin 4 → ℝ :=
  ![2014 / 10000, 161 / 10000, 6792 / 10000, 8360 / 10000]

/-- Uniform constraint tolerance vector $d_i = 1/10$ for the first appendix test problem. -/
noncomputable def appendixA1Tol : Fin 4 → ℝ := fun _ ↦ 1 / 10

/-- Exact cost vector $c \in \mathbb{R}^6$ of the first appendix test problem. -/
noncomputable def appendixA1Cost : Fin 6 → ℝ :=
  ![-17005 / 10000, -43370 / 10000, -35848 / 10000, 77951 / 10000, 4787 / 10000, 93360 / 10000]

/-- Reported four-decimal super-optimum candidate for the first appendix test problem. -/
noncomputable def appendixA1SuperOpt : Fin 6 → ℝ :=
  ![1964 / 10000, 1215 / 10000, 174 / 10000, 0, 0, 0]

/-- All entries of `appendixA1Matrix` lie in $[0, 1]$. -/
theorem isFuzzyMatrix_appendixA1Matrix : IsFuzzyMatrix appendixA1Matrix := by
  rw [isFuzzyMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [appendixA1Matrix]

/-- All entries of `appendixA1Rhs` lie in $[0, 1]$. -/
theorem isFuzzyVec_appendixA1Rhs : IsFuzzyVec appendixA1Rhs := by
  rw [isFuzzyVec_iff]
  intro i
  fin_cases i <;> norm_num [appendixA1Rhs]

private lemma maxSol_appendixA1_col {j : Fin 6} {v : ℝ} (hv1 : v ≤ 1)
    (hdom1 : appendixA1Rhs 1 < appendixA1Matrix 1 j)
    (hdiv1 : appendixA1Rhs 1 / appendixA1Matrix 1 j ≤ v)
    (hle : ∀ i : Fin 4, appendixA1Rhs i < appendixA1Matrix i j →
      v ≤ appendixA1Rhs i / appendixA1Matrix i j) :
    maxSol appendixA1Matrix appendixA1Rhs j = v := by
  apply le_antisymm
  · exact le_trans
      (maxSol_le_div_of_mem_dominatingRows (mem_dominatingRows_iff.mpr hdom1)) hdiv1
  · rw [le_maxSol_iff]
    exact ⟨hv1, fun i hi ↦ hle i (mem_dominatingRows_iff.mp hi)⟩

/-- Exact closed-form crisp optimal solution of the first appendix test problem. -/
theorem crispOptSol_appendixA1 :
    crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost =
      ![161 / 866, 23 / 200, 161 / 9757, 0, 0, 0] := by
  funext j
  fin_cases j
  · change crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost 0 =
      ![161 / 866, 23 / 200, 161 / 9757, 0, 0, 0] 0
    rw [crispOptSol_of_neg (by norm_num [appendixA1Cost])]
    refine maxSol_appendixA1_col (by norm_num) (by norm_num [appendixA1Matrix, appendixA1Rhs])
      (by norm_num [appendixA1Matrix, appendixA1Rhs]) (fun i hi ↦ ?_)
    fin_cases i
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
    · norm_num [appendixA1Matrix, appendixA1Rhs]
    · norm_num [appendixA1Matrix, appendixA1Rhs]
    · norm_num [appendixA1Matrix, appendixA1Rhs]
  · change crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost 1 =
      ![161 / 866, 23 / 200, 161 / 9757, 0, 0, 0] 1
    rw [crispOptSol_of_neg (by norm_num [appendixA1Cost])]
    refine maxSol_appendixA1_col (by norm_num) (by norm_num [appendixA1Matrix, appendixA1Rhs])
      (by norm_num [appendixA1Matrix, appendixA1Rhs]) (fun i hi ↦ ?_)
    fin_cases i
    · norm_num [appendixA1Matrix, appendixA1Rhs]
    · norm_num [appendixA1Matrix, appendixA1Rhs]
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
  · change crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost 2 =
      ![161 / 866, 23 / 200, 161 / 9757, 0, 0, 0] 2
    rw [crispOptSol_of_neg (by norm_num [appendixA1Cost])]
    refine maxSol_appendixA1_col (by norm_num) (by norm_num [appendixA1Matrix, appendixA1Rhs])
      (by norm_num [appendixA1Matrix, appendixA1Rhs]) (fun i hi ↦ ?_)
    fin_cases i
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
    · norm_num [appendixA1Matrix, appendixA1Rhs]
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
    · norm_num [appendixA1Matrix, appendixA1Rhs] at hi
  · exact crispOptSol_of_nonneg (by norm_num [appendixA1Cost])
  · exact crispOptSol_of_nonneg (by norm_num [appendixA1Cost])
  · exact crispOptSol_of_nonneg (by norm_num [appendixA1Cost])

private lemma maxProdRow_appendixA1SuperOpt_one :
    maxProdRow appendixA1Matrix appendixA1SuperOpt 1 = 1701 / 100000 := by
  apply le_antisymm
  · rw [maxProdRow_le_iff]
    intro j
    fin_cases j <;> norm_num [appendixA1Matrix, appendixA1SuperOpt]
  · exact le_trans (by norm_num [appendixA1Matrix, appendixA1SuperOpt])
      (entry_mul_le_maxProdRow appendixA1Matrix appendixA1SuperOpt 1 1)

private lemma maxProdRow_appendixA1SuperOpt_le_of_ne_one {i : Fin 4} (hi : i ≠ 1) :
    maxProdRow appendixA1Matrix appendixA1SuperOpt i ≤ appendixA1Rhs i := by
  fin_cases i
  · rw [maxProdRow_le_iff]
    intro j
    fin_cases j <;> norm_num [appendixA1Matrix, appendixA1Rhs, appendixA1SuperOpt]
  · contradiction
  · rw [maxProdRow_le_iff]
    intro j
    fin_cases j <;> norm_num [appendixA1Matrix, appendixA1Rhs, appendixA1SuperOpt]
  · rw [maxProdRow_le_iff]
    intro j
    fin_cases j <;> norm_num [appendixA1Matrix, appendixA1Rhs, appendixA1SuperOpt]

private lemma dotProduct_appendixA1_crisp :
    appendixA1Cost ⬝ᵥ crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost =
      -738535195861 / 844956200000 := by
  rw [crispOptSol_appendixA1, dotProduct_fin6]
  norm_num [appendixA1Cost]

private lemma dotProduct_appendixA1SuperOpt :
    appendixA1Cost ⬝ᵥ appendixA1SuperOpt = -46164961 / 50000000 := by
  rw [dotProduct_fin6]
  norm_num [appendixA1Cost, appendixA1SuperOpt]

/-- Total membership at `appendixA1SuperOpt` strictly exceeds $99/100$. -/
theorem totalMembership_appendixA1SuperOpt_gt :
    99 / 100 < totalMembership appendixA1Matrix appendixA1Rhs appendixA1Tol appendixA1Cost
      (1 / 2) (1 / 10) appendixA1SuperOpt := by
  have hle : 9909 / 10000 ≤ totalMembership appendixA1Matrix appendixA1Rhs appendixA1Tol
      appendixA1Cost (1 / 2) (1 / 10) appendixA1SuperOpt := by
    rw [le_totalMembership_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [objMembership_def, bestTargetObj_def, dotProduct_appendixA1_crisp,
        dotProduct_appendixA1SuperOpt]
      rw [rampMembership_of_gt_of_le (by norm_num) (by norm_num)]
      norm_num
    · by_cases hi : i = 1
      · subst hi
        rw [constraintMembership_def, maxProdRow_appendixA1SuperOpt_one]
        rw [rampMembership_of_gt_of_le (by norm_num [appendixA1Rhs])
          (by norm_num [appendixA1Rhs, appendixA1Tol])]
        norm_num [appendixA1Rhs, appendixA1Tol]
      · rw [constraintMembership_def,
          rampMembership_of_le (maxProdRow_appendixA1SuperOpt_le_of_ne_one hi)]
        norm_num
  linarith

/-- The candidate `appendixA1SuperOpt` is a genuine super-optimum for the first appendix test
problem with strictly lower objective inside $[z_0, z_0 + d_0]$ and admissible crisp violations. -/
theorem isSuperOptimum_appendixA1SuperOpt :
    IsSuperOptimum appendixA1Matrix appendixA1Rhs appendixA1Tol appendixA1Cost
        (1 / 2) (1 / 10) appendixA1SuperOpt ∧
      appendixA1Cost ⬝ᵥ appendixA1SuperOpt <
        appendixA1Cost ⬝ᵥ crispOptSol appendixA1Matrix appendixA1Rhs appendixA1Cost ∧
      appendixA1Cost ⬝ᵥ appendixA1SuperOpt ∈
        Set.Icc (bestTargetObj appendixA1Matrix appendixA1Rhs appendixA1Cost (1 / 2) (1 / 10))
          (bestTargetObj appendixA1Matrix appendixA1Rhs appendixA1Cost (1 / 2) (1 / 10) +
            1 / 10) ∧
      ∀ i, crispViolation appendixA1Matrix appendixA1Rhs appendixA1SuperOpt i < 1 / 10 := by
  refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
  · have htol : appendixA1Tol = fun _ ↦ 1 / 10 := rfl
    rw [isSuperOptimum_iff, htol, totalMembership_crispOptSol_half isFuzzyMatrix_appendixA1Matrix
      isFuzzyVec_appendixA1Rhs appendixA1Cost, ← htol]
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, lt_trans (by norm_num) totalMembership_appendixA1SuperOpt_gt⟩
    · fin_cases j <;> norm_num [appendixA1SuperOpt]
    · fin_cases j <;> norm_num [appendixA1SuperOpt]
  · rw [dotProduct_appendixA1SuperOpt, dotProduct_appendixA1_crisp]
    norm_num
  · rw [bestTargetObj_def, dotProduct_appendixA1_crisp, dotProduct_appendixA1SuperOpt, Set.mem_Icc]
    norm_num
  · rw [crispViolation_def, max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    by_cases hi : i = 1
    · subst hi
      rw [maxProdRow_appendixA1SuperOpt_one]
      norm_num [appendixA1Rhs]
    · have hle := maxProdRow_appendixA1SuperOpt_le_of_ne_one hi
      linarith

/-! ### Part 3: Compiling disproofs of literal source typos -/

/-- Strictly positive $2 \times 2$ fuzzy matrix witnessing the row-vs-column subscript discrepancy
in the dominating-row set and crisp threshold formula. -/
noncomputable def indexSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0 => ![1 / 2, 1 / 2]
    | 1 => ![4 / 5, 4 / 5]

/-- Right-hand side vector $b = (1/5, 3/5)$ accompanying `indexSwapMatrix`. -/
noncomputable def indexSwapRhs : Fin 2 → ℝ := ![1 / 5, 3 / 5]

/-- Literal column-indexed upper-bound formula obtained when $a_{ij} > b_i$ is written as
$a_{ij} > b_j$ on a square instance. -/
noncomputable def typoUpperBound {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (j : n) : ℝ := by
  classical
  exact Finset.univ.fold min 1 (fun i ↦ if b j < A i j then b i / A i j else 1)

private lemma le_typoUpperBound_of_forall {n : Type*} [Fintype n] {A : Matrix n n ℝ} {b : n → ℝ}
    {j : n} {r : ℝ} (hr1 : r ≤ 1) (hall : ∀ i, b j < A i j → r ≤ b i / A i j) :
    r ≤ typoUpperBound A b j := by
  classical
  simp only [typoUpperBound]
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simpa using hr1
  | insert x s _ ih =>
    rw [Finset.fold_insert_idem, le_min_iff]
    refine ⟨?_, ih⟩
    split_ifs with hi
    · exact hall x hi
    · exact hr1

/-- Literal crisp threshold formula obtained when $c_j < 0$ is written as $c_j < b_j$. -/
noncomputable def typoCrispOptSol {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b c : n → ℝ)
    (j : n) : ℝ := by
  classical
  exact if c j < b j then maxSol A b j else 0

/-- Replacing $a_{ij} > b_i$ by $a_{ij} > b_j$ yields a box unequal to `crispFeasibleSet`, even
when every column's literal index set is nonempty. -/
theorem crispFeasibleSet_ne_typoUpperBound_box :
    IsFuzzyMatrix indexSwapMatrix ∧ IsFuzzyVec indexSwapRhs ∧
      (∀ j : Fin 2, {i : Fin 2 | indexSwapRhs j < indexSwapMatrix i j}.Nonempty) ∧
      crispFeasibleSet indexSwapMatrix indexSwapRhs ≠
        Set.Icc (0 : Fin 2 → ℝ) (typoUpperBound indexSwapMatrix indexSwapRhs) := by
  refine ⟨?_, ?_, fun j ↦ ?_, fun heq ↦ ?_⟩
  · rw [isFuzzyMatrix_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [indexSwapMatrix]
  · rw [isFuzzyVec_iff]
    intro i
    fin_cases i <;> norm_num [indexSwapRhs]
  · refine ⟨1, ?_⟩
    fin_cases j <;> norm_num [indexSwapMatrix, indexSwapRhs]
  · have hx_box : (![0, 3 / 4] : Fin 2 → ℝ) ∈
        Set.Icc (0 : Fin 2 → ℝ) (typoUpperBound indexSwapMatrix indexSwapRhs) := by
      rw [Set.mem_Icc]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ ?_⟩
      fin_cases j
      · change 0 ≤ typoUpperBound indexSwapMatrix indexSwapRhs 0
        refine le_typoUpperBound_of_forall (by norm_num) (fun i _ ↦ ?_)
        fin_cases i <;> norm_num [indexSwapMatrix, indexSwapRhs]
      · change 3 / 4 ≤ typoUpperBound indexSwapMatrix indexSwapRhs 1
        refine le_typoUpperBound_of_forall (by norm_num) (fun i hi ↦ ?_)
        fin_cases i
        · norm_num [indexSwapMatrix, indexSwapRhs] at hi
        · norm_num [indexSwapMatrix, indexSwapRhs]
    rw [← heq, mem_crispFeasibleSet_iff] at hx_box
    have h0 := (maxProdRow_le_iff.mp (hx_box.2 0)) 1
    norm_num [indexSwapMatrix, indexSwapRhs] at h0

/-- Replacing $c_j < 0$ by $c_j < b_j$ (even when $c_j < b_i$ for all $i, j$) produces a vector
that fails to minimize $c^\top x$ over `crispFeasibleSet`. -/
theorem not_isMinOn_typoCrispOptSol :
    (∀ i j : Fin 2, (![1 / 10, 1 / 10] : Fin 2 → ℝ) j < indexSwapRhs i) ∧
      ¬ IsMinOn ((![1 / 10, 1 / 10] : Fin 2 → ℝ) ⬝ᵥ ·)
        (crispFeasibleSet indexSwapMatrix indexSwapRhs)
        (typoCrispOptSol indexSwapMatrix indexSwapRhs ![1 / 10, 1 / 10]) := by
  have hb : IsFuzzyVec indexSwapRhs := crispFeasibleSet_ne_typoUpperBound_box.2.1
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [indexSwapRhs], fun hmin ↦ ?_⟩
  have h0_le := isMinOn_iff.mp hmin 0 (zero_mem_crispFeasibleSet hb)
  have hdom0 : (0 : Fin 2) ∈ dominatingRows indexSwapMatrix indexSwapRhs 0 := by
    rw [mem_dominatingRows_iff]
    norm_num [indexSwapMatrix, indexSwapRhs]
  have hpos0 : 2 / 5 ≤ maxSol indexSwapMatrix indexSwapRhs 0 := by
    rw [le_maxSol_iff]
    refine ⟨by norm_num, fun i _ ↦ ?_⟩
    fin_cases i <;> norm_num [indexSwapMatrix, indexSwapRhs]
  have hpos1 : 0 ≤ maxSol indexSwapMatrix indexSwapRhs 1 := maxSol_nonneg hb 1
  have htypo (j : Fin 2) : typoCrispOptSol indexSwapMatrix indexSwapRhs ![1 / 10, 1 / 10] j =
      maxSol indexSwapMatrix indexSwapRhs j := by
    classical
    simp only [typoCrispOptSol]
    split_ifs with h
    · rfl
    · exfalso
      fin_cases j <;> norm_num [indexSwapRhs] at h
  rw [dotProduct_fin2, dotProduct_fin2, htypo 0, htypo 1] at h0_le
  norm_num at h0_le
  linarith

/-- Writing $B_0 - D_0(a_i \varphi x)$ in place of $B_i - D_i(a_i \varphi x)$ disagrees with
`lambdaRow` on the $2 \times 3$ benchmark. -/
theorem objScaledRow_ne_lambdaRow_benchmark :
    objBound benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) -
        invTol (1 / 10) * maxProdRow benchmarkMatrix benchmarkSuperOpt 1 ≠
      lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 1 benchmarkSuperOpt := by
  rw [objBound_benchmark, invTol_def, lambdaRow_def, constraintBound_def, constraintInvTol_def,
    maxProdRow_benchmarkSuperOpt.2]
  norm_num [benchmarkRhs, benchmarkTol]

/-- Literal outer-maximum auxiliary objective $\max_{i=0}^m \lambda_i(x)$. -/
noncomputable def maxLambdaObj {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ :=
  max (lambda0 A b c v d₀ x)
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lambdaRow A b d i x))

/-- Defining $\Lambda$ with an outer maximum instead of an outer minimum disagrees with `bigLambda`
in both maximum value and maximizer set on $[0, 1]^3$. -/
theorem maxLambdaObj_disagrees_on_benchmark :
    IsMaxOn (maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost (1 / 2) (1 / 10))
        (Set.Icc (0 : Fin 3 → ℝ) 1) ![1, 1, 0] ∧
      maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
          (1 / 2) (1 / 10) ![1, 1, 0] ≠
        bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
          (1 / 2) (1 / 10) benchmarkSuperOpt ∧
      ¬ IsMaxOn (maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
          (1 / 2) (1 / 10)) (Set.Icc (0 : Fin 3 → ℝ) 1) benchmarkSuperOpt ∧
      ¬ IsMaxOn (bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
          (1 / 2) (1 / 10)) (Set.Icc (0 : Fin 3 → ℝ) 1) ![1, 1, 0] := by
  have hval110 : maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10) ![1, 1, 0] = 25 / 2 := by
    have hl0 : lambda0 benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) ![1, 1, 0] =
        25 / 2 := by
      rw [lambda0_def, objBound_benchmark, invTol_def, dotProduct_fin3]
      norm_num [benchmarkCost]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol i ![1, 1, 0]) ≤ 25 / 2 := by
      rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> dsimp only
      · have hnn : 0 ≤ maxProdRow benchmarkMatrix ![1, 1, 0] 0 :=
          maxProdRow_nonneg isFuzzyMatrix_benchmarkMatrix (fun j ↦ by fin_cases j <;> norm_num) 0
        rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
        norm_num [benchmarkRhs, benchmarkTol]
        linarith
      · have hnn : 0 ≤ maxProdRow benchmarkMatrix ![1, 1, 0] 1 :=
          maxProdRow_nonneg isFuzzyMatrix_benchmarkMatrix (fun j ↦ by fin_cases j <;> norm_num) 1
        rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
        norm_num [benchmarkRhs, benchmarkTol]
        linarith
    rw [maxLambdaObj, hl0, max_eq_left hsup]
  have hmax110 : IsMaxOn (maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10)) (Set.Icc (0 : Fin 3 → ℝ) 1) ![1, 1, 0] := by
    rw [isMaxOn_iff, hval110]
    intro x ⟨hx0, hx1⟩
    simp only [maxLambdaObj, max_le_iff, Finset.sup'_le_iff]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [lambda0_def, objBound_benchmark, invTol_def, dotProduct_fin3]
      have h0 : x 0 ≤ 1 := hx1 0
      have h1 : x 1 ≤ 1 := hx1 1
      have h2 : 0 ≤ x 2 := hx0 2
      norm_num [benchmarkCost]
      linarith
    · fin_cases i <;> dsimp only
      · have hnn : 0 ≤ maxProdRow benchmarkMatrix x 0 :=
          maxProdRow_nonneg isFuzzyMatrix_benchmarkMatrix hx0 0
        rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
        norm_num [benchmarkRhs, benchmarkTol]
        linarith
      · have hnn : 0 ≤ maxProdRow benchmarkMatrix x 1 :=
          maxProdRow_nonneg isFuzzyMatrix_benchmarkMatrix hx0 1
        rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
        norm_num [benchmarkRhs, benchmarkTol]
        linarith
  have h110_mem : (![1, 1, 0] : Fin 3 → ℝ) ∈ Set.Icc (0 : Fin 3 → ℝ) 1 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩
  refine ⟨hmax110, ?_, fun hmax_sup ↦ ?_, fun hbig_110 ↦ ?_⟩
  · rw [hval110, bigLambda_benchmarkSuperOpt]
    norm_num
  · have hle := isMaxOn_iff.mp hmax_sup ![1, 1, 0] h110_mem
    rw [hval110] at hle
    have hub : maxLambdaObj benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
        (1 / 2) (1 / 10) benchmarkSuperOpt ≤ 5 := by
      simp only [maxLambdaObj, max_le_iff, Finset.sup'_le_iff]
      refine ⟨?_, fun i _ ↦ ?_⟩
      · rw [lambda0_def, objBound_benchmark, invTol_def, dotProduct_fin3]
        norm_num [benchmarkCost, benchmarkSuperOpt]
      · fin_cases i
        · change lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 0 benchmarkSuperOpt ≤ 5
          rw [lambdaRow_def, constraintBound_def, constraintInvTol_def,
            maxProdRow_benchmarkSuperOpt.1]
          norm_num [benchmarkRhs, benchmarkTol]
        · change lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 1 benchmarkSuperOpt ≤ 5
          rw [lambdaRow_def, constraintBound_def, constraintInvTol_def,
            maxProdRow_benchmarkSuperOpt.2]
          norm_num [benchmarkRhs, benchmarkTol]
    linarith
  · have hsup_mem : benchmarkSuperOpt ∈ Set.Icc (0 : Fin 3 → ℝ) 1 :=
      ⟨fun j ↦ by fin_cases j <;> norm_num [benchmarkSuperOpt],
        fun j ↦ by fin_cases j <;> norm_num [benchmarkSuperOpt]⟩
    have hle := isMaxOn_iff.mp hbig_110 benchmarkSuperOpt hsup_mem
    rw [bigLambda_benchmarkSuperOpt] at hle
    have hrow1 : bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
        (1 / 2) (1 / 10) ![1, 1, 0] ≤
        lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol 1 ![1, 1, 0] :=
      bigLambda_le_lambdaRow _ _ _ _ _ _ _ 1
    have hmp : (9 / 10 : ℝ) ≤ maxProdRow benchmarkMatrix ![1, 1, 0] 1 := by
      simpa [benchmarkMatrix] using entry_mul_le_maxProdRow benchmarkMatrix ![1, 1, 0] 1 0
    rw [lambdaRow_def] at hrow1
    have hrhs1 : constraintBound benchmarkRhs benchmarkTol 1 -
        constraintInvTol benchmarkTol 1 * maxProdRow benchmarkMatrix ![1, 1, 0] 1 =
        23 / 5 - 10 * maxProdRow benchmarkMatrix ![1, 1, 0] 1 := by
      rw [constraintBound_def, constraintInvTol_def]
      norm_num [benchmarkRhs, benchmarkTol]
    rw [hrhs1] at hrow1
    linarith

/-- After the first simplification resets $(0, 0)$ to $0$, the coordinate function $\lambda_{00}$
is constant and therefore neither strictly decreasing on $[0, 1]$ nor on $\mathbb{R}$. -/
theorem not_strictAnti_lambdaEntry_firstSimplified :
    IsFuzzyMatrix (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) ∧
      0 < benchmarkTol 0 ∧
      ¬ StrictAntiOn
        (lambdaEntry (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) benchmarkRhs
          benchmarkTol 0 0) (Set.Icc (0 : ℝ) 1) ∧
      ¬ StrictAnti
        (lambdaEntry (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) benchmarkRhs
          benchmarkTol 0 0) := by
  have heq01 : lambdaEntry (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) benchmarkRhs
      benchmarkTol 0 0 1 =
      lambdaEntry (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) benchmarkRhs
        benchmarkTol 0 0 0 := by
    rw [lambdaEntry_def, lambdaEntry_def, firstSimplifiedMatrix_benchmark_entries.1]
    ring
  have hnot_on : ¬ StrictAntiOn
      (lambdaEntry (firstSimplifiedMatrix benchmarkMatrix benchmarkRhs) benchmarkRhs
        benchmarkTol 0 0) (Set.Icc (0 : ℝ) 1) := by
    intro hanti
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    linarith
  exact ⟨isFuzzyMatrix_firstSimplifiedMatrix isFuzzyMatrix_benchmarkMatrix benchmarkRhs,
    by norm_num [benchmarkTol], hnot_on, fun hanti ↦ hnot_on (hanti.strictAntiOn _)⟩

/-- Genuine fuzzy data can have negative-cost columns while `activeNegCols` is empty for a row. -/
theorem activeNegCols_benchmark_highRhs_empty :
    IsFuzzyMatrix benchmarkMatrix ∧ IsFuzzyVec (![4 / 5, 9 / 10] : Fin 2 → ℝ) ∧
      (negCostCols benchmarkCost).Nonempty ∧
      activeNegCols benchmarkMatrix ![4 / 5, 9 / 10] benchmarkCost 0 = ∅ := by
  refine ⟨isFuzzyMatrix_benchmarkMatrix, ?_, ⟨0, by norm_num [benchmarkCost]⟩, ?_⟩
  · rw [isFuzzyVec_iff]
    intro i
    fin_cases i <;> norm_num
  · ext j
    rw [mem_activeNegCols_iff]
    fin_cases j <;> norm_num [benchmarkMatrix, benchmarkCost]

/-- Single-row $1 \times 2$ fuzzy matrix witnessing $\lambda_i(x) \ne \min_{j \in J'_i}
\lambda_{ij}(x_j)$ when $\lambda_i(x) > 1$. -/
noncomputable def rowGapMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![4 / 5, 2 / 5]

/-- Even when all non-negative-cost coordinates vanish and $J'_0 = \{0\}$ is nonempty,
$\lambda_0(x) = 2$ differs from $\min_{j \in J'_0} \lambda_{0j}(x_j) = \lambda_{00}(x_0) = 6$. -/
theorem lambdaRow_ne_activeNegCols_lambdaEntry :
    IsFuzzyMatrix rowGapMatrix ∧ IsFuzzyVec (![1 / 2] : Fin 1 → ℝ) ∧
      (∀ j ∉ negCostCols (![-1, -1] : Fin 2 → ℝ), (![0, 1] : Fin 2 → ℝ) j = 0) ∧
      activeNegCols rowGapMatrix ![1 / 2] ![-1, -1] 0 = {0} ∧
      lambdaRow rowGapMatrix ![1 / 2] ![1 / 10] 0 ![0, 1] = 2 ∧
      lambdaEntry rowGapMatrix ![1 / 2] ![1 / 10] 0 0 ((![0, 1] : Fin 2 → ℝ) 0) = 6 := by
  refine ⟨?_, ?_, fun j hj ↦ ?_, ?_, ?_, ?_⟩
  · rw [isFuzzyMatrix_iff]
    intro i j
    fin_cases i
    fin_cases j <;> norm_num [rowGapMatrix]
  · rw [isFuzzyVec_iff]
    intro i
    fin_cases i
    norm_num
  · rw [mem_negCostCols_iff] at hj
    fin_cases j <;> norm_num at hj
  · ext j
    rw [mem_activeNegCols_iff, Set.mem_singleton_iff]
    fin_cases j <;> norm_num [rowGapMatrix]
  · have hmp : maxProdRow rowGapMatrix ![0, 1] 0 = 2 / 5 := by
      apply le_antisymm
      · rw [maxProdRow_le_iff]
        intro j
        fin_cases j <;> norm_num [rowGapMatrix]
      · exact le_trans (by norm_num [rowGapMatrix])
          (entry_mul_le_maxProdRow rowGapMatrix ![0, 1] 0 1)
    rw [lambdaRow_def, constraintBound_def, constraintInvTol_def, hmp]
    norm_num
  · rw [lambdaEntry_def, constraintBound_def, constraintInvTol_def]
    norm_num [rowGapMatrix]

/-- Without restricting $j_0$ to negative-cost columns $J'$, a column absent from every $J'_i$
need not take value $1$ at any maximizer of `bigLambda` on $[0, 1]^3$. -/
theorem not_eq_one_benchmarkSuperOpt_posCost :
    (∀ i, (2 : Fin 3) ∉ activeNegCols benchmarkMatrix benchmarkRhs benchmarkCost i) ∧
      IsMaxOn (bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost (1 / 2) (1 / 10))
        (Set.Icc (0 : Fin 3 → ℝ) 1) benchmarkSuperOpt ∧
      benchmarkSuperOpt 2 = 0 ∧
      ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        IsMaxOn (bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
          (1 / 2) (1 / 10)) (Set.Icc (0 : Fin 3 → ℝ) 1) x → x 2 ≠ 1 := by
  refine ⟨fun i ↦ ?_, isMaxOn_bigLambda_benchmarkSuperOpt, by norm_num [benchmarkSuperOpt],
    fun x hx hmax hx2 ↦ ?_⟩
  · rw [mem_activeNegCols_iff]
    norm_num [benchmarkCost]
  · have hsup_mem : benchmarkSuperOpt ∈ Set.Icc (0 : Fin 3 → ℝ) 1 :=
      ⟨fun j ↦ by fin_cases j <;> norm_num [benchmarkSuperOpt],
        fun j ↦ by fin_cases j <;> norm_num [benchmarkSuperOpt]⟩
    have hge : (49 / 58 : ℝ) ≤ bigLambda benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
        (1 / 2) (1 / 10) x := by
      rw [← bigLambda_benchmarkSuperOpt]
      exact isMaxOn_iff.mp hmax benchmarkSuperOpt hsup_mem
    have hl0 := bigLambda_le_lambda0 benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10) x
    rw [lambda0_def] at hl0
    have hl0_rhs : objBound benchmarkMatrix benchmarkRhs benchmarkCost (1 / 2) (1 / 10) -
        invTol (1 / 10) * (benchmarkCost ⬝ᵥ x) =
        -(35 / 2) - 10 * (-2 * x 0 + -x 1 + 3) := by
      rw [objBound_benchmark, invTol_def, dotProduct_fin3, hx2]
      norm_num [benchmarkCost]
    rw [hl0_rhs] at hl0
    have hrow1 := bigLambda_le_lambdaRow benchmarkMatrix benchmarkRhs benchmarkTol benchmarkCost
      (1 / 2) (1 / 10) x 1
    have hmp10 : (9 / 10 : ℝ) * x 0 ≤ maxProdRow benchmarkMatrix x 1 := by
      simpa [benchmarkMatrix] using entry_mul_le_maxProdRow benchmarkMatrix x 1 0
    rw [lambdaRow_def] at hrow1
    have hrhs1 : constraintBound benchmarkRhs benchmarkTol 1 -
        constraintInvTol benchmarkTol 1 * maxProdRow benchmarkMatrix x 1 =
        23 / 5 - 10 * maxProdRow benchmarkMatrix x 1 := by
      rw [constraintBound_def, constraintInvTol_def]
      norm_num [benchmarkRhs, benchmarkTol]
    rw [hrhs1] at hrow1
    have hx1 : x 1 ≤ 1 := hx.2 1
    linarith

/-- Single-row $1 \times 2$ fuzzy matrix with a zero-cost dominating column witnessing that
resetting $a_{i_0 j_0}$ to $0$ without zero-projecting $x_{j_0}$ alters maximizers on $[0, 1]^2$.
-/
noncomputable def zeroCostDomMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![1 / 2, 4 / 5]

private lemma crispOptSol_zeroCostDom (A : Matrix (Fin 1) (Fin 2) ℝ)
    (hA0 : A 0 0 = 1 / 2) :
    crispOptSol A ![1 / 5] ![-1, 0] = ![2 / 5, 0] := by
  funext j
  fin_cases j
  · change crispOptSol A ![1 / 5] ![-1, 0] 0 = ![2 / 5, 0] 0
    rw [crispOptSol_of_neg (by norm_num)]
    apply le_antisymm
    · have hdom : (0 : Fin 1) ∈ dominatingRows A ![1 / 5] 0 := by
        rw [mem_dominatingRows_iff, hA0]
        norm_num
      exact le_trans (maxSol_le_div_of_mem_dominatingRows hdom) (by rw [hA0]; norm_num)
    · rw [le_maxSol_iff]
      refine ⟨by norm_num, fun i _ ↦ ?_⟩
      fin_cases i
      change ![2 / 5, 0] 0 ≤ ![1 / 5] 0 / A 0 0
      rw [hA0]
      norm_num
  · exact crispOptSol_of_nonneg (by norm_num)

/-- When $c_{j_0} = 0$ and $a_{i_0 j_0} > b_{i_0}$, we have $j_0 \notin J'_{i_0}$, yet a global
maximizer of `bigLambda` after `resetCrispEntry` fails to maximize `bigLambda` on $[0, 1]^2$ for
the unreduced matrix. -/
theorem resetCrispEntry_zeroCost_not_isMaxOn :
    IsFuzzyMatrix zeroCostDomMatrix ∧ IsFuzzyVec (![1 / 5] : Fin 1 → ℝ) ∧
      (1 : Fin 2) ∉ activeNegCols zeroCostDomMatrix ![1 / 5] ![-1, 0] 0 ∧
      IsMaxOn (bigLambda (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![1 / 10]
          ![-1, 0] (1 / 2) (1 / 10)) (Set.Icc (0 : Fin 2 → ℝ) 1) ![13 / 30, 1] ∧
      lambdaRow zeroCostDomMatrix ![1 / 5] ![1 / 10] 0 ![13 / 30, 1] = -5 ∧
      ¬ IsMaxOn (bigLambda zeroCostDomMatrix ![1 / 5] ![1 / 10] ![-1, 0] (1 / 2) (1 / 10))
          (Set.Icc (0 : Fin 2 → ℝ) 1) ![13 / 30, 1] := by
  have hcrisp_orig : crispOptSol zeroCostDomMatrix ![1 / 5] ![-1, 0] = ![2 / 5, 0] :=
    crispOptSol_zeroCostDom zeroCostDomMatrix (by norm_num [zeroCostDomMatrix])
  have h00_reset : resetCrispEntry zeroCostDomMatrix 0 1 0 0 = 1 / 2 := by
    rw [resetCrispEntry_of_ne zeroCostDomMatrix (by decide)]
    norm_num [zeroCostDomMatrix]
  have hcrisp_reset : crispOptSol (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![-1, 0] =
      ![2 / 5, 0] :=
    crispOptSol_zeroCostDom (resetCrispEntry zeroCostDomMatrix 0 1) h00_reset
  have hval_reset : bigLambda (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![1 / 10]
      ![-1, 0] (1 / 2) (1 / 10) ![13 / 30, 1] = 5 / 6 := by
    have hl0 : lambda0 (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![-1, 0]
        (1 / 2) (1 / 10) ![13 / 30, 1] = 5 / 6 := by
      rw [lambda0_def, objBound_def, bestTargetObj_def, hcrisp_reset, invTol_def,
        dotProduct_fin2, dotProduct_fin2]
      norm_num
    apply le_antisymm
    · exact le_trans (bigLambda_le_lambda0 _ _ _ _ _ _ _) (le_of_eq hl0)
    · rw [le_bigLambda_iff, hl0]
      refine ⟨le_rfl, fun i ↦ ?_⟩
      fin_cases i
      have hmp : maxProdRow (resetCrispEntry zeroCostDomMatrix 0 1) ![13 / 30, 1] 0 ≤
          13 / 60 := by
        rw [maxProdRow_le_iff]
        intro j
        fin_cases j
        · change resetCrispEntry zeroCostDomMatrix 0 1 0 0 * ![13 / 30, 1] 0 ≤ 13 / 60
          rw [h00_reset]
          norm_num
        · change resetCrispEntry zeroCostDomMatrix 0 1 0 1 * ![13 / 30, 1] 1 ≤ 13 / 60
          rw [resetCrispEntry_self]
          norm_num
      rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
      norm_num
      linarith
  have hrow_orig : lambdaRow zeroCostDomMatrix ![1 / 5] ![1 / 10] 0 ![13 / 30, 1] = -5 := by
    have hmp : maxProdRow zeroCostDomMatrix ![13 / 30, 1] 0 = 4 / 5 := by
      apply le_antisymm
      · rw [maxProdRow_le_iff]
        intro j
        fin_cases j <;> norm_num [zeroCostDomMatrix]
      · exact le_trans (by norm_num [zeroCostDomMatrix])
          (entry_mul_le_maxProdRow zeroCostDomMatrix ![13 / 30, 1] 0 1)
    rw [lambdaRow_def, constraintBound_def, constraintInvTol_def, hmp]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hrow_orig, fun hmax_orig ↦ ?_⟩
  · rw [isFuzzyMatrix_iff]
    intro i j
    fin_cases i
    fin_cases j <;> norm_num [zeroCostDomMatrix]
  · rw [isFuzzyVec_iff]
    intro i
    fin_cases i
    norm_num
  · rw [mem_activeNegCols_iff]
    norm_num
  · rw [isMaxOn_iff, hval_reset]
    intro y _
    have hl0 := bigLambda_le_lambda0 (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![1 / 10]
      ![-1, 0] (1 / 2) (1 / 10) y
    rw [lambda0_def, objBound_def, bestTargetObj_def, hcrisp_reset, invTol_def,
      dotProduct_fin2, dotProduct_fin2] at hl0
    norm_num at hl0
    have hrow := bigLambda_le_lambdaRow (resetCrispEntry zeroCostDomMatrix 0 1) ![1 / 5] ![1 / 10]
      ![-1, 0] (1 / 2) (1 / 10) y 0
    have hmp0 : (1 / 2 : ℝ) * y 0 ≤
        maxProdRow (resetCrispEntry zeroCostDomMatrix 0 1) y 0 := by
      have h := entry_mul_le_maxProdRow (resetCrispEntry zeroCostDomMatrix 0 1) y 0 0
      rwa [h00_reset] at h
    rw [lambdaRow_def, constraintBound_def, constraintInvTol_def] at hrow
    norm_num at hrow
    linarith
  · have hmem0 : (![13 / 30, 0] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩
    have hle := isMaxOn_iff.mp hmax_orig ![13 / 30, 0] hmem0
    have hub : bigLambda zeroCostDomMatrix ![1 / 5] ![1 / 10] ![-1, 0]
        (1 / 2) (1 / 10) ![13 / 30, 1] ≤ -5 := by
      rw [← hrow_orig]
      exact bigLambda_le_lambdaRow _ _ _ _ _ _ _ 0
    have hlb : (5 / 6 : ℝ) ≤ bigLambda zeroCostDomMatrix ![1 / 5] ![1 / 10] ![-1, 0]
        (1 / 2) (1 / 10) ![13 / 30, 0] := by
      rw [le_bigLambda_iff]
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [lambda0_def, objBound_def, bestTargetObj_def, hcrisp_orig, invTol_def,
          dotProduct_fin2, dotProduct_fin2]
        norm_num
      · fin_cases i
        have hmp : maxProdRow zeroCostDomMatrix ![13 / 30, 0] 0 ≤ 13 / 60 := by
          rw [maxProdRow_le_iff]
          intro j
          fin_cases j <;> norm_num [zeroCostDomMatrix]
        rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
        norm_num
        linarith
    linarith

end Papers.arxiv_2309_05624
