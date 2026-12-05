module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Soboleva, Alice Hoover, Melinda
   Koelling, "Meeting Energy Needs by Balancing Cost and Sustainability through Linear
   Programming", arXiv:2311.15820v1, https://arxiv.org/abs/2311.15820. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Baseline Six-Source and Annual Wind–Solar Linear Programs

This module formalizes under standard Lean axioms the baseline linear programming models,
exact primal–dual solutions, lifecycle emissions comparisons, land-area capacity derivations, and
capital-budget and emissions feasibility thresholds from the initial six-source and annual
wind–solar analyses of Soboleva, Hoover, and Koelling (`arXiv:2311.15820v1`):

1. **Six-source cost-minimization linear program**: levelized cost vector `model3Cost` over
   onshore wind, hybrid solar, nuclear, geothermal, combined-cycle natural gas, and hydroelectric
   generation (`Fin 6 → ℝ`), single-row demand constraint `model3Matrix *ᵥ x ≥ model3Rhs E` with
   `x ≥ 0`, dual optimal shadow price `model3DualOpt = 37.50`, unique primal optimality of the
   pure natural-gas plan `gasOnlyPlan E` for every nonnegative demand `0 ≤ E`, and optimal value
   `37.50 * E`.
2. **Lifecycle carbon emissions comparison**: conventional and clean emissions rate vectors
   `table2ConventionalEmissions` and `table2CleanEmissions`, showing that natural gas (`490,000`
   g CO₂/MWh) strictly exceeds every clean/renewable source (wind `4,970`, geothermal `38,000`,
   nuclear `42,200`, solar `45,000` g CO₂/MWh) and that wind has the strictly smallest rate.
3. **Annual wind–solar linear program and space derivations**: cost, lifecycle emissions, and
   levelized capital cost vectors `windSolarCost`, `windSolarEmissionsRate`, and
   `windSolarCapitalRate` (`Fin 2 → ℝ`), exact integer-floor derivations of the wind (`47,475,469`
   MWh) and rooftop solar (`344,900` MWh) land-use bounds, five-row inequality-form constraint
   system `(model4Matrix, model4Rhs)`, unique primal optimality of pure wind generation
   `model4Opt = ![25621059, 0]`, dual optimality of `model4DualOpt = ![37.80, 0, 0, 0, 0]`, and
   exact optimal cost `4842380151 / 5` (`968,476,030.20` USD).
4. **Minimum capital budget and project emissions feasibility thresholds**: sharp feasibility
   characterizations `14065961391 / 20 ≤ B` (`703,298,069.55` USD) and `127336663230 ≤ M`
   (`127,336,663,230` g CO₂) for the parametric budget and emissions linear programs, cross-source
   capital lower bounds across wind, solar, and nuclear (`70.8` USD/MWh) together with the
   geothermal exception witness (`21.8` USD/MWh), and universal clean-source emissions lower bounds
   across wind, solar, nuclear (`49,000` and `42,200` g CO₂/MWh), and geothermal (`38,000`
   g CO₂/MWh).

## Main declarations

- `Papers.arxiv_2311_15820.model3Cost`, `Papers.arxiv_2311_15820.model3Matrix`,
  `Papers.arxiv_2311_15820.model3Rhs`, `Papers.arxiv_2311_15820.gasOnlyPlan`,
  `Papers.arxiv_2311_15820.model3DualOpt`.
- `Papers.arxiv_2311_15820.isIneqPrimalFeasible_model3_iff`,
  `Papers.arxiv_2311_15820.isIneqPrimalFeasible_gasOnlyPlan`,
  `Papers.arxiv_2311_15820.isIneqDualOptimal_model3DualOpt`,
  `Papers.arxiv_2311_15820.isIneqPrimalOptimal_model3_iff`,
  `Papers.arxiv_2311_15820.sInf_model3_eq`.
- `Papers.arxiv_2311_15820.table2ConventionalEmissions`,
  `Papers.arxiv_2311_15820.table2CleanEmissions`,
  `Papers.arxiv_2311_15820.table2CleanEmissions_lt_naturalGas`.
- `Papers.arxiv_2311_15820.windSolarCost`, `Papers.arxiv_2311_15820.windSolarEmissionsRate`,
  `Papers.arxiv_2311_15820.windSolarCapitalRate`,
  `Papers.arxiv_2311_15820.natFloor_wind_space_bound`,
  `Papers.arxiv_2311_15820.natFloor_solar_space_bound`.
- `Papers.arxiv_2311_15820.model4Matrix`, `Papers.arxiv_2311_15820.model4Rhs`,
  `Papers.arxiv_2311_15820.model4Opt`, `Papers.arxiv_2311_15820.model4DualOpt`,
  `Papers.arxiv_2311_15820.isIneqPrimalFeasible_model4_iff`,
  `Papers.arxiv_2311_15820.isIneqPrimalOptimal_model4_iff`,
  `Papers.arxiv_2311_15820.isIneqDualOptimal_model4DualOpt`,
  `Papers.arxiv_2311_15820.sInf_model4_eq`.
- `Papers.arxiv_2311_15820.model4RhsWithBudget`,
  `Papers.arxiv_2311_15820.exists_isIneqPrimalFeasible_model4WithBudget_iff`,
  `Papers.arxiv_2311_15820.not_exists_isIneqPrimalFeasible_model4_of_budget_le`,
  `Papers.arxiv_2311_15820.wind_solar_nuclear_capital_ge_of_demand`,
  `Papers.arxiv_2311_15820.windSolarNuclearCapital_ge_of_nonneg_sum`,
  `Papers.arxiv_2311_15820.geothermal_capital_lt_wind_min_budget`.
- `Papers.arxiv_2311_15820.model4RhsWithEmissions`,
  `Papers.arxiv_2311_15820.exists_isIneqPrimalFeasible_model4WithEmissions_iff`,
  `Papers.arxiv_2311_15820.four_source_emissions_ge_mul_of_le_sum`,
  `Papers.arxiv_2311_15820.four_source_emissions_ge_min_of_demand`,
  `Papers.arxiv_2311_15820.four_source_emissions_eq_min_iff`,
  `Papers.arxiv_2311_15820.fourSourceEmissions_ge_of_nonneg_sum`.

## Source correspondence

Source paper: Daria Soboleva, Alice Hoover, and Melinda Koelling, *Meeting Energy Needs by
Balancing Cost and Sustainability through Linear Programming*, `arXiv:2311.15820v1`:
- `\label{section_3_very_first_model}`,
  `\label{initial_objective_equation_1}`: six-source LCOE vector `model3Cost`, demand constraint
  `model3Matrix` / `model3Rhs`, unique optimal combined-cycle natural-gas solution `gasOnlyPlan`,
  `isIneqPrimalOptimal_model3_iff`, `isIneqDualOptimal_model3DualOpt`, and `sInf_model3_eq`.
- `\label{Table:emissions}`: `table2ConventionalEmissions`, `table2CleanEmissions`,
  `table2CleanEmissions_lt_naturalGas`, `table2CleanEmissions_lt_conventional`, and
  `clean_mix_emissions_lt_gasOnly_of_pos`.
- `\label{section_4_model_using_solar_and_wind_no_space_constraint}`, `\label{space_4_1_5}`:
  Chicago residual demand arithmetic,
  `windSolarCost`, `windSolarEmissionsRate`, `windSolarCapitalRate`, Illinois wind land budget
  `illinois_wind_land_budget_eq`, and exact space bounds `natFloor_wind_space_bound`,
  `wind_space_area_le_of_le`, `natFloor_solar_space_bound`, and `solar_space_area_le_of_le`.
- `\label{section_4_linear_program_model}`, `\label{space_4_2}`: `model4Matrix`, `model4Rhs`, and
  `isIneqPrimalFeasible_model4_iff`.
- `\label{section_4_results}`, `\label{tab:linear_program_results_model_4}`: `model4Opt`,
  `model4DualOpt`, `isIneqPrimalOptimal_model4_iff`, `isIneqDualOptimal_model4DualOpt`,
  `sInf_model4_eq`, `exists_isIneqPrimalFeasible_model4WithBudget_iff`,
  `not_exists_isIneqPrimalFeasible_model4_of_budget_le`,
  `wind_solar_nuclear_capital_ge_of_demand`, `geothermal_capital_lt_wind_min_budget`,
  `exists_isIneqPrimalFeasible_model4WithEmissions_iff`, `four_source_emissions_ge_mul_of_le_sum`,
  `four_source_emissions_ge_min_of_demand`, and `four_source_emissions_eq_min_iff`.

## Formalization Notes

None. Note on numerical presentation in `\label{tab:linear_program_results_model_4}`: Table 4
displays integer-truncated dollar figures for pure-wind capital cost (`703,298,069` for
`27.45 * 25,621,059 = 703,298,069.55 = 14065961391 / 20`, see `natFloor_model4Opt_capital`) and
objective cost (`968,476,030` for `37.80 * 25,621,059 = 968,476,030.20 = 4842380151 / 5`, see
`natFloor_model4Opt_cost`), and reports direct turbine footprint space (`191,133,100` ft² via
`7.46` ft²/MWh, `natFloor_model4Opt_direct_footprint`) whereas constraint `\label{space_4_1_5}`
bounds total wind project site area via `1065.6` ft²/MWh.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_15820

/-! ### Six-source cost-minimization linear program -/

/-- Levelized cost of energy (in USD per MWh) across the six generation sources:
`0` onshore wind (`37.80`), `1` hybrid solar (`58.62`), `2` nuclear (`96.2`), `3` geothermal
(`39.61`), `4` combined-cycle natural gas (`37.50`), and `5` hydroelectric (`63.9`). -/
def model3Cost : Fin 6 → ℝ := ![37.80, 58.62, 96.2, 39.61, 37.50, 63.9]

lemma model3Cost_def : model3Cost = ![37.80, 58.62, 96.2, 39.61, 37.50, 63.9] := rfl
@[simp, grind =] lemma model3Cost_zero : model3Cost 0 = 37.80 := rfl
@[simp, grind =] lemma model3Cost_one : model3Cost 1 = 58.62 := rfl
@[simp, grind =] lemma model3Cost_two : model3Cost 2 = 96.2 := rfl
@[simp, grind =] lemma model3Cost_three : model3Cost 3 = 39.61 := rfl
@[simp, grind =] lemma model3Cost_four : model3Cost 4 = 37.50 := rfl
@[simp, grind =] lemma model3Cost_five : model3Cost 5 = 63.9 := rfl

private lemma sum_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_six]

/-- Explicit linear objective expansion of `model3Cost ⬝ᵥ x`. -/
@[simp, grind =]
theorem model3Cost_dotProduct (x : Fin 6 → ℝ) :
    model3Cost ⬝ᵥ x =
      37.80 * x 0 + 58.62 * x 1 + 96.2 * x 2 + 39.61 * x 3 + 37.50 * x 4 + 63.9 * x 5 := by
  simp [dotProduct, sum_fin6]

/-- Combined-cycle natural gas (`index 4`) has the lowest LCOE among all six energy sources. -/
theorem model3Cost_four_le (j : Fin 6) : model3Cost 4 ≤ model3Cost j := by
  fin_cases j <;> norm_num

/-- Combined-cycle natural gas (`index 4`) is strictly cheaper per MWh than every other source in
`model3Cost`. -/
theorem model3Cost_four_lt_of_ne {j : Fin 6} (hj : j ≠ 4) : model3Cost 4 < model3Cost j := by
  fin_cases j <;> simp_all <;> norm_num

/-- Single-row all-ones constraint matrix `1 × 6` summing annual MWh across the six sources. -/
def model3Matrix : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of fun _ _ ↦ 1

lemma model3Matrix_def : model3Matrix = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] lemma model3Matrix_apply (i : Fin 1) (j : Fin 6) : model3Matrix i j = 1 := rfl

/-- Applying `model3Matrix` to `x` sums all six source outputs as a `Finset` sum. -/
theorem model3Matrix_mulVec_apply_sum (x : Fin 6 → ℝ) (i : Fin 1) :
    (model3Matrix *ᵥ x) i = ∑ j, x j := by
  simp [Matrix.mulVec, dotProduct]

/-- Applying `model3Matrix` to `x` yields the six-term sum `x 0 + x 1 + x 2 + x 3 + x 4 + x 5`. -/
@[simp, grind =]
theorem model3Matrix_mulVec_apply (x : Fin 6 → ℝ) (i : Fin 1) :
    (model3Matrix *ᵥ x) i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  rw [model3Matrix_mulVec_apply_sum, sum_fin6]

/-- Applying `model3Matrixᵀ` to a dual scalar `y : Fin 1 → ℝ` replicates `y 0` across `Fin 6`. -/
@[simp, grind =]
theorem model3Matrix_transpose_mulVec_apply (y : Fin 1 → ℝ) (j : Fin 6) :
    (model3Matrixᵀ *ᵥ y) j = y 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Single-row annual energy demand right-hand side `fun _ ↦ E` (in MWh). -/
def model3Rhs (E : ℝ) : Fin 1 → ℝ := fun _ ↦ E

lemma model3Rhs_def (E : ℝ) : model3Rhs E = fun _ ↦ E := rfl
@[simp, grind =] lemma model3Rhs_apply (E : ℝ) (i : Fin 1) : model3Rhs E i = E := rfl

/-- Dual objective evaluation `model3Rhs E ⬝ᵥ y = E * y 0`. -/
@[simp, grind =]
theorem model3Rhs_dotProduct (E : ℝ) (y : Fin 1 → ℝ) : model3Rhs E ⬝ᵥ y = E * y 0 := by
  simp [dotProduct]

/-- Generation plan meeting demand `E` exclusively via combined-cycle natural gas (`index 4`). -/
def gasOnlyPlan (E : ℝ) : Fin 6 → ℝ := fun j ↦ if j = 4 then E else 0

lemma gasOnlyPlan_def (E : ℝ) : gasOnlyPlan E = fun j ↦ if j = 4 then E else 0 := rfl
lemma gasOnlyPlan_apply (E : ℝ) (j : Fin 6) : gasOnlyPlan E j = if j = 4 then E else 0 := rfl
@[simp, grind =] lemma gasOnlyPlan_zero (E : ℝ) : gasOnlyPlan E 0 = 0 := rfl
@[simp, grind =] lemma gasOnlyPlan_one (E : ℝ) : gasOnlyPlan E 1 = 0 := rfl
@[simp, grind =] lemma gasOnlyPlan_two (E : ℝ) : gasOnlyPlan E 2 = 0 := rfl
@[simp, grind =] lemma gasOnlyPlan_three (E : ℝ) : gasOnlyPlan E 3 = 0 := rfl
@[simp, grind =] lemma gasOnlyPlan_four (E : ℝ) : gasOnlyPlan E 4 = E := rfl
@[simp, grind =] lemma gasOnlyPlan_five (E : ℝ) : gasOnlyPlan E 5 = 0 := rfl

/-- Total cost of `gasOnlyPlan E` under `model3Cost` is `37.50 * E`. -/
theorem model3Cost_dotProduct_gasOnlyPlan (E : ℝ) : model3Cost ⬝ᵥ gasOnlyPlan E = 37.50 * E := by
  simp

/-- Optimal dual multiplier `fun _ ↦ 37.50` (in USD per MWh) for the six-source LP. -/
def model3DualOpt : Fin 1 → ℝ := fun _ ↦ 37.50

lemma model3DualOpt_def : model3DualOpt = fun _ ↦ 37.50 := rfl
@[simp, grind =] lemma model3DualOpt_apply (i : Fin 1) : model3DualOpt i = 37.50 := rfl

/-- Dual objective value of `model3DualOpt` at demand `E` equals `37.50 * E`. -/
theorem model3Rhs_dotProduct_model3DualOpt (E : ℝ) :
    model3Rhs E ⬝ᵥ model3DualOpt = 37.50 * E := by
  simp [mul_comm]

/-- Explicit coordinate characterization of primal feasibility for the six-source LP. -/
@[simp high, grind =]
theorem isIneqPrimalFeasible_model3_iff {E : ℝ} {x : Fin 6 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model3Matrix (model3Rhs E) x ↔
      E ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 ∧ ∀ j, 0 ≤ x j := by
  simp [LinearProgramming.isIneqPrimalFeasible_iff]

/-- Summation form of primal feasibility for the six-source LP. -/
theorem isIneqPrimalFeasible_model3_iff_sum {E : ℝ} {x : Fin 6 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model3Matrix (model3Rhs E) x ↔
      E ≤ ∑ j, x j ∧ ∀ j, 0 ≤ x j := by
  rw [isIneqPrimalFeasible_model3_iff, sum_fin6]

/-- Explicit characterization of dual feasibility for the six-source LP: `0 ≤ y 0 ≤ 37.50`. -/
@[simp high, grind =]
theorem isIneqDualFeasible_model3_iff {y : Fin 1 → ℝ} :
    LinearProgramming.IsIneqDualFeasible model3Matrix model3Cost y ↔
      0 ≤ y 0 ∧ y 0 ≤ 37.50 := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun ⟨hy, h0⟩ ↦ ⟨h0 0, by simpa using hy 4⟩, fun ⟨h0, hle⟩ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [model3Matrix_transpose_mulVec_apply]
    exact hle.trans (by simpa using model3Cost_four_le j)
  · fin_cases i; exact h0

/-- For every nonnegative demand `0 ≤ E`, `gasOnlyPlan E` is primal feasible for the six-source
LP. -/
theorem isIneqPrimalFeasible_gasOnlyPlan {E : ℝ} (hE : 0 ≤ E) :
    LinearProgramming.IsIneqPrimalFeasible model3Matrix (model3Rhs E) (gasOnlyPlan E) := by
  rw [isIneqPrimalFeasible_model3_iff]
  refine ⟨by simp, fun j ↦ ?_⟩
  fin_cases j <;> simp [hE]

/-- `model3DualOpt` is dual feasible for the six-source LP. -/
theorem isIneqDualFeasible_model3DualOpt :
    LinearProgramming.IsIneqDualFeasible model3Matrix model3Cost model3DualOpt := by
  rw [isIneqDualFeasible_model3_iff]; norm_num

/-- For every nonnegative demand `0 ≤ E`, `model3DualOpt` is dual optimal for the six-source LP. -/
theorem isIneqDualOptimal_model3DualOpt {E : ℝ} (hE : 0 ≤ E) :
    LinearProgramming.IsIneqDualOptimal model3Matrix (model3Rhs E) model3Cost model3DualOpt := by
  rw [LinearProgramming.isIneqDualOptimal_iff]
  refine ⟨isIneqDualFeasible_model3DualOpt, fun y' hy' ↦ ?_⟩
  rw [isIneqDualFeasible_model3_iff] at hy'
  simp only [model3Rhs_dotProduct, model3DualOpt_apply]
  exact mul_le_mul_of_nonneg_left hy'.2 hE

/-- Exact reduced-cost decomposition of `model3Cost ⬝ᵥ x - 37.50 * E` into demand surplus and
non-gas generation coordinates. -/
theorem model3Cost_sub_min_eq (E : ℝ) (x : Fin 6 → ℝ) :
    model3Cost ⬝ᵥ x - 37.50 * E =
      37.50 * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - E) +
        0.30 * x 0 + 21.12 * x 1 + 58.7 * x 2 + 2.11 * x 3 + 26.4 * x 5 := by
  rw [model3Cost_dotProduct]
  ring

/-- For every nonnegative demand `0 ≤ E`, `gasOnlyPlan E` is primal optimal for the six-source
LP. -/
theorem isIneqPrimalOptimal_gasOnlyPlan {E : ℝ} (hE : 0 ≤ E) :
    LinearProgramming.IsIneqPrimalOptimal
      model3Matrix (model3Rhs E) model3Cost (gasOnlyPlan E) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
  exact ⟨isIneqPrimalFeasible_gasOnlyPlan hE, model3DualOpt, isIneqDualFeasible_model3DualOpt,
    by rw [model3Cost_dotProduct_gasOnlyPlan, model3Rhs_dotProduct_model3DualOpt]⟩

/-- For every nonnegative demand `0 ≤ E`, `gasOnlyPlan E` is the unique primal optimal solution of
the six-source cost-minimization LP. -/
theorem isIneqPrimalOptimal_model3_iff {E : ℝ} (hE : 0 ≤ E) {x : Fin 6 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model3Matrix (model3Rhs E) model3Cost x ↔
      x = gasOnlyPlan E := by
  refine ⟨fun hx ↦ ?_, fun hEq ↦ hEq ▸ isIneqPrimalOptimal_gasOnlyPlan hE⟩
  have hfeas := hx.isIneqPrimalFeasible
  rw [isIneqPrimalFeasible_model3_iff] at hfeas
  obtain ⟨hsum, hnonneg⟩ := hfeas
  have hle := hx.le_dotProduct (isIneqPrimalFeasible_gasOnlyPlan hE)
  rw [model3Cost_dotProduct_gasOnlyPlan] at hle
  have hgap := model3Cost_sub_min_eq E x
  have hx0 := hnonneg 0; have hx1 := hnonneg 1; have hx2 := hnonneg 2
  have hx3 := hnonneg 3; have hx5 := hnonneg 5
  funext j
  fin_cases j <;> simp <;> linarith

/-- For every nonnegative demand `0 ≤ E`, the infimal total cost of the six-source LP equals
`37.50 * E`. -/
theorem sInf_model3_eq {E : ℝ} (hE : 0 ≤ E) :
    sInf ((model3Cost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model3Matrix (model3Rhs E) x}) = 37.50 * E := by
  rw [← (isIneqPrimalOptimal_gasOnlyPlan hE).dotProduct_eq_sInf, model3Cost_dotProduct_gasOnlyPlan]

/-- For every nonnegative demand `0 ≤ E`, the supremal dual value of the six-source LP equals
`37.50 * E`. -/
theorem sSup_model3Dual_eq {E : ℝ} (hE : 0 ≤ E) :
    sSup ((model3Rhs E ⬝ᵥ ·) ''
      {y | LinearProgramming.IsIneqDualFeasible model3Matrix model3Cost y}) = 37.50 * E := by
  rw [← (isIneqDualOptimal_model3DualOpt hE).dotProduct_eq_sSup,
    model3Rhs_dotProduct_model3DualOpt]

/-! ### Lifecycle carbon emissions comparison across conventional and clean sources -/

/-- Lifecycle carbon emissions rates (in g CO₂ per MWh) of the four non-clean conventional energy
sources: `0` coal (`820,000`), `1` natural gas (`490,000`), `2` petroleum oil (`1,106,765`), and
`3` biomass (`230,000`). -/
def table2ConventionalEmissions : Fin 4 → ℝ := ![820000, 490000, 1106765, 230000]

lemma table2ConventionalEmissions_def :
    table2ConventionalEmissions = ![820000, 490000, 1106765, 230000] := rfl
@[simp, grind =] lemma table2ConventionalEmissions_zero :
    table2ConventionalEmissions 0 = 820000 := rfl
@[simp, grind =] lemma table2ConventionalEmissions_one :
    table2ConventionalEmissions 1 = 490000 := rfl
@[simp, grind =] lemma table2ConventionalEmissions_two :
    table2ConventionalEmissions 2 = 1106765 := rfl
@[simp, grind =] lemma table2ConventionalEmissions_three :
    table2ConventionalEmissions 3 = 230000 := rfl

/-- Lifecycle carbon emissions rates (in g CO₂ per MWh) of the four clean/renewable energy sources:
`0` onshore wind (`4,970`), `1` silicon solar (`45,000`), `2` nuclear (`42,200`), and `3`
geothermal (`38,000`). -/
def table2CleanEmissions : Fin 4 → ℝ := ![4970, 45000, 42200, 38000]

lemma table2CleanEmissions_def : table2CleanEmissions = ![4970, 45000, 42200, 38000] := rfl
@[simp, grind =] lemma table2CleanEmissions_zero : table2CleanEmissions 0 = 4970 := rfl
@[simp, grind =] lemma table2CleanEmissions_one : table2CleanEmissions 1 = 45000 := rfl
@[simp, grind =] lemma table2CleanEmissions_two : table2CleanEmissions 2 = 42200 := rfl
@[simp, grind =] lemma table2CleanEmissions_three : table2CleanEmissions 3 = 38000 := rfl

/-- Explicit linear combination of lifecycle emissions across the four clean/renewable sources. -/
@[simp, grind =]
theorem table2CleanEmissions_dotProduct (x : Fin 4 → ℝ) :
    table2CleanEmissions ⬝ᵥ x = 4970 * x 0 + 45000 * x 1 + 42200 * x 2 + 38000 * x 3 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- Every clean/renewable source in `table2CleanEmissions` emits strictly less CO₂ per MWh than
natural gas (`490,000` g CO₂/MWh). -/
theorem table2CleanEmissions_lt_naturalGas (i : Fin 4) :
    table2CleanEmissions i < 490000 := by
  fin_cases i <;> norm_num

/-- Every clean/renewable source in `table2CleanEmissions` emits strictly less CO₂ per MWh than
every conventional source in `table2ConventionalEmissions`. -/
theorem table2CleanEmissions_lt_conventional (i j : Fin 4) :
    table2CleanEmissions i < table2ConventionalEmissions j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Onshore wind (`index 0`, `4,970` g CO₂/MWh) has strictly lower lifecycle emissions than every
other clean/renewable source in `table2CleanEmissions`. -/
theorem wind_emissions_lt_table2Clean_of_ne {i : Fin 4} (hi : i ≠ 0) :
    table2CleanEmissions 0 < table2CleanEmissions i := by
  fin_cases i <;> simp_all <;> norm_num

/-- For any positive annual demand `0 < E`, replacing `gasOnlyPlan E` (`490,000 * E` g CO₂) by any
nonnegative mix `x : Fin 4 → ℝ` of clean/renewable sources summing to `E` strictly reduces total
annual carbon emissions. -/
theorem clean_mix_emissions_lt_gasOnly_of_pos {E : ℝ} (hE : 0 < E) {x : Fin 4 → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = E) :
    table2CleanEmissions ⬝ᵥ x < 490000 * E := by
  rw [Fin.sum_univ_four] at hsum
  rw [table2CleanEmissions_dotProduct]
  have h0 := hx0 0; have h1 := hx0 1; have h2 := hx0 2; have h3 := hx0 3
  linarith

/-! ### Annual wind–solar linear program and land-area capacity bounds -/

/-- Levelized total cost vector (in USD per MWh) for onshore wind (`37.80`) and hybrid solar
(`58.62`). -/
def windSolarCost : Fin 2 → ℝ := ![37.80, 58.62]

lemma windSolarCost_def : windSolarCost = ![37.80, 58.62] := rfl
@[simp, grind =] lemma windSolarCost_zero : windSolarCost 0 = 37.80 := rfl
@[simp, grind =] lemma windSolarCost_one : windSolarCost 1 = 58.62 := rfl

/-- Explicit objective expansion `windSolarCost ⬝ᵥ x = 37.80 * x 0 + 58.62 * x 1`. -/
@[grind =]
theorem windSolarCost_dotProduct (x : Fin 2 → ℝ) :
    windSolarCost ⬝ᵥ x = 37.80 * x 0 + 58.62 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Lifecycle carbon emissions rate vector (in g CO₂ per MWh) for onshore wind (`4,970`) and
hybrid solar (`45,000`). -/
def windSolarEmissionsRate : Fin 2 → ℝ := ![4970, 45000]

lemma windSolarEmissionsRate_def : windSolarEmissionsRate = ![4970, 45000] := rfl
@[simp, grind =] lemma windSolarEmissionsRate_zero : windSolarEmissionsRate 0 = 4970 := rfl
@[simp, grind =] lemma windSolarEmissionsRate_one : windSolarEmissionsRate 1 = 45000 := rfl

/-- Explicit emissions expansion `windSolarEmissionsRate ⬝ᵥ x = 4970 * x 0 + 45000 * x 1`. -/
@[grind =]
theorem windSolarEmissionsRate_dotProduct (x : Fin 2 → ℝ) :
    windSolarEmissionsRate ⬝ᵥ x = 4970 * x 0 + 45000 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Levelized capital construction cost vector (in USD per MWh) for onshore wind (`27.45`) and
hybrid solar (`39.12`). -/
def windSolarCapitalRate : Fin 2 → ℝ := ![27.45, 39.12]

lemma windSolarCapitalRate_def : windSolarCapitalRate = ![27.45, 39.12] := rfl
@[simp, grind =] lemma windSolarCapitalRate_zero : windSolarCapitalRate 0 = 27.45 := rfl
@[simp, grind =] lemma windSolarCapitalRate_one : windSolarCapitalRate 1 = 39.12 := rfl

/-- Explicit capital cost expansion `windSolarCapitalRate ⬝ᵥ x = 27.45 * x 0 + 39.12 * x 1`. -/
@[grind =]
theorem windSolarCapitalRate_dotProduct (x : Fin 2 → ℝ) :
    windSolarCapitalRate ⬝ᵥ x = 27.45 * x 0 + 39.12 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Subtracting Illinois nuclear (`52.63%`), wind (`12.27%`), solar (`1.50%`), and hydroelectric
(`0.06%`) shares leaves `33.54%` of Chicago's `76,389,561` MWh total consumption, rounding within
`1 / 2` MWh to the annual target `25,621,059` MWh. -/
theorem chicago_annual_demand_derivation :
    (1 : ℝ) - (0.5263 + 0.1227 + 0.0150 + 0.0006) = 0.3354 ∧
      |(76389561 : ℝ) * 0.3354 - 25621059| < 1 / 2 := by
  norm_num

/-- Dedicating `1 / 15` of the `47%` unoccupied portion of Illinois (`1,614,570,000,000` ft²)
yields the exact wind land budget `50,589,860,000` ft². -/
theorem illinois_wind_land_budget_eq :
    (0.47 : ℝ) * 1614570000000 / 15 = 50589860000 := by
  norm_num

/-- Exact integer floor of the wind site-area bound `50,589,860,000 / 1065.6` (`47,475,469`
MWh). -/
theorem natFloor_wind_space_bound :
    ⌊(50589860000 : ℝ) / 1065.6⌋₊ = 47475469 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- Any wind generation `x₀ ≤ 47,475,469` MWh satisfies the project site-area inequality
`1065.6 * x₀ ≤ 50,589,860,000` ft². -/
theorem wind_space_area_le_of_le {x₀ : ℝ} (hx₀ : x₀ ≤ 47475469) :
    1065.6 * x₀ ≤ 50589860000 := by
  linarith

/-- For integer MWh `n : ℕ`, `n ≤ 47,475,469` holds iff `1065.6 * n ≤ 50,589,860,000`. -/
theorem nat_le_wind_cap_iff (n : ℕ) :
    n ≤ 47475469 ↔ (1065.6 : ℝ) * (n : ℝ) ≤ 50589860000 := by
  refine ⟨fun h ↦ wind_space_area_le_of_le (by exact_mod_cast h), fun h ↦ ?_⟩
  by_contra! hlt
  have hge : (47475470 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
  linarith

/-- Exact integer floor of the Chicago rooftop solar bound `70,532,107 / 204.5` (`344,900` MWh). -/
theorem natFloor_solar_space_bound :
    ⌊(70532107 : ℝ) / 204.5⌋₊ = 344900 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- Any solar generation `x₁ ≤ 344,900` MWh fits within Chicago's `70,532,107` ft² building
rooftop footprint at `204.5` ft² per MWh. -/
theorem solar_space_area_le_of_le {x₁ : ℝ} (hx₁ : x₁ ≤ 344900) :
    204.5 * x₁ ≤ 70532107 := by
  linarith

/-- For integer MWh `n : ℕ`, `n ≤ 344,900` holds iff `204.5 * n ≤ 70,532,107`. -/
theorem nat_le_solar_cap_iff (n : ℕ) :
    n ≤ 344900 ↔ (204.5 : ℝ) * (n : ℝ) ≤ 70532107 := by
  refine ⟨fun h ↦ solar_space_area_le_of_le (by exact_mod_cast h), fun h ↦ ?_⟩
  by_contra! hlt
  have hge : (344901 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
  linarith

/-- Five-row constraint matrix (`Fin 5 × Fin 2`) for the annual wind–solar LP in `A *ᵥ x ≥ b`
inequality form: row `0` annual demand, row `1` negated emissions cap, row `2` negated capital
budget, row `3` negated wind space cap, and row `4` negated rooftop solar space cap. -/
def model4Matrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -4970
    | ⟨1, _⟩, ⟨1, _⟩ => -45000
    | ⟨2, _⟩, ⟨0, _⟩ => -27.45
    | ⟨2, _⟩, ⟨1, _⟩ => -39.12
    | ⟨3, _⟩, ⟨0, _⟩ => -1
    | ⟨3, _⟩, ⟨1, _⟩ => 0
    | ⟨4, _⟩, ⟨0, _⟩ => 0
    | ⟨4, _⟩, ⟨1, _⟩ => -1

lemma model4Matrix_def :
    model4Matrix =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => 1
        | ⟨1, _⟩, ⟨0, _⟩ => -4970
        | ⟨1, _⟩, ⟨1, _⟩ => -45000
        | ⟨2, _⟩, ⟨0, _⟩ => -27.45
        | ⟨2, _⟩, ⟨1, _⟩ => -39.12
        | ⟨3, _⟩, ⟨0, _⟩ => -1
        | ⟨3, _⟩, ⟨1, _⟩ => 0
        | ⟨4, _⟩, ⟨0, _⟩ => 0
        | ⟨4, _⟩, ⟨1, _⟩ => -1 := rfl

/-- Demand row (`row 0`) of `model4Matrix *ᵥ x`. -/
@[simp, grind =] theorem model4Matrix_mulVec_zero (x : Fin 2 → ℝ) :
    (model4Matrix *ᵥ x) 0 = x 0 + x 1 := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Negated emissions row (`row 1`) of `model4Matrix *ᵥ x`. -/
@[simp, grind =] theorem model4Matrix_mulVec_one (x : Fin 2 → ℝ) :
    (model4Matrix *ᵥ x) 1 = -(4970 * x 0 + 45000 * x 1) := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Negated capital budget row (`row 2`) of `model4Matrix *ᵥ x`. -/
@[simp, grind =] theorem model4Matrix_mulVec_two (x : Fin 2 → ℝ) :
    (model4Matrix *ᵥ x) 2 = -(27.45 * x 0 + 39.12 * x 1) := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Negated wind capacity row (`row 3`) of `model4Matrix *ᵥ x`. -/
@[simp, grind =] theorem model4Matrix_mulVec_three (x : Fin 2 → ℝ) :
    (model4Matrix *ᵥ x) 3 = -x 0 := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Negated rooftop solar capacity row (`row 4`) of `model4Matrix *ᵥ x`. -/
@[simp, grind =] theorem model4Matrix_mulVec_four (x : Fin 2 → ℝ) :
    (model4Matrix *ᵥ x) 4 = -x 1 := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sum_fin5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by simp only [Fin.sum_univ_five]

/-- Wind column (`col 0`) of `model4Matrixᵀ *ᵥ y`. -/
@[simp, grind =] theorem model4Matrix_transpose_mulVec_zero (y : Fin 5 → ℝ) :
    (model4Matrixᵀ *ᵥ y) 0 = y 0 - 4970 * y 1 - 27.45 * y 2 - y 3 := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, sum_fin5]; ring

/-- Solar column (`col 1`) of `model4Matrixᵀ *ᵥ y`. -/
@[simp, grind =] theorem model4Matrix_transpose_mulVec_one (y : Fin 5 → ℝ) :
    (model4Matrixᵀ *ᵥ y) 1 = y 0 - 45000 * y 1 - 39.12 * y 2 - y 4 := by
  simp [model4Matrix, Matrix.mulVec, dotProduct, sum_fin5]; ring

/-- Right-hand side vector `Fin 5 → ℝ` for the annual wind–solar LP: demand `25,621,059` MWh,
emissions cap `3.578 × 10¹²` g CO₂, capital budget `2 × 10⁹` USD, wind space cap `47,475,469` MWh,
and solar rooftop cap `344,900` MWh. -/
def model4Rhs : Fin 5 → ℝ :=
  ![25621059, -(3.578 * 10 ^ 12), -(2 * 10 ^ 9), -47475469, -344900]

lemma model4Rhs_def :
    model4Rhs = ![25621059, -(3.578 * 10 ^ 12), -(2 * 10 ^ 9), -47475469, -344900] := rfl
@[simp, grind =] lemma model4Rhs_zero : model4Rhs 0 = 25621059 := rfl
@[simp, grind =] lemma model4Rhs_one : model4Rhs 1 = -(3.578 * 10 ^ 12) := rfl
@[simp, grind =] lemma model4Rhs_two : model4Rhs 2 = -(2 * 10 ^ 9) := rfl
@[simp, grind =] lemma model4Rhs_three : model4Rhs 3 = -47475469 := rfl
@[simp, grind =] lemma model4Rhs_four : model4Rhs 4 = -344900 := rfl

private lemma forall_fin5_iff {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Primal feasibility characterization for `model4Matrix` with an arbitrary five-row right-hand
side `b : Fin 5 → ℝ`. -/
theorem isIneqPrimalFeasible_model4Matrix_iff {b : Fin 5 → ℝ} {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model4Matrix b x ↔
      b 0 ≤ x 0 + x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ -b 1 ∧ 27.45 * x 0 + 39.12 * x 1 ≤ -b 2 ∧
        x 0 ≤ -b 3 ∧ x 1 ≤ -b 4 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin5_iff, Fin.forall_fin_two]
  simp only [model4Matrix_mulVec_zero, model4Matrix_mulVec_one, model4Matrix_mulVec_two,
    model4Matrix_mulVec_three, model4Matrix_mulVec_four, le_neg]
  tauto

/-- Explicit five-constraint characterization of primal feasibility for the annual wind–solar
linear program. -/
@[simp high, grind =] theorem isIneqPrimalFeasible_model4_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model4Matrix model4Rhs x ↔
      25621059 ≤ x 0 + x 1 ∧
        4970 * x 0 + 45000 * x 1 ≤ 3.578 * 10 ^ 12 ∧
        27.45 * x 0 + 39.12 * x 1 ≤ 2 * 10 ^ 9 ∧
        x 0 ≤ 47475469 ∧ x 1 ≤ 344900 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [isIneqPrimalFeasible_model4Matrix_iff]; simp

/-- Explicit characterization of dual feasibility for the annual wind–solar linear program. -/
@[simp high, grind =] theorem isIneqDualFeasible_model4_iff {y : Fin 5 → ℝ} :
    LinearProgramming.IsIneqDualFeasible model4Matrix windSolarCost y ↔
      y 0 - 4970 * y 1 - 27.45 * y 2 - y 3 ≤ 37.80 ∧
        y 0 - 45000 * y 1 - 39.12 * y 2 - y 4 ≤ 58.62 ∧
        0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 := by
  rw [LinearProgramming.isIneqDualFeasible_iff, Fin.forall_fin_two, forall_fin5_iff]
  simp only [model4Matrix_transpose_mulVec_zero, model4Matrix_transpose_mulVec_one,
    windSolarCost_zero, windSolarCost_one]
  tauto

/-! ### Optimal pure-wind solution and dual certificate -/

/-- Optimal pure-wind annual generation plan `![25621059, 0]` (in MWh) for the annual wind–solar
linear program. -/
def model4Opt : Fin 2 → ℝ := ![25621059, 0]

lemma model4Opt_def : model4Opt = ![25621059, 0] := rfl
@[simp, grind =] lemma model4Opt_zero : model4Opt 0 = 25621059 := rfl
@[simp, grind =] lemma model4Opt_one : model4Opt 1 = 0 := rfl

/-- Dual optimal shadow-price vector `![37.80, 0, 0, 0, 0]` for the annual wind–solar LP. -/
def model4DualOpt : Fin 5 → ℝ := ![37.80, 0, 0, 0, 0]

lemma model4DualOpt_def : model4DualOpt = ![37.80, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma model4DualOpt_zero : model4DualOpt 0 = 37.80 := rfl
@[simp, grind =] lemma model4DualOpt_one : model4DualOpt 1 = 0 := rfl
@[simp, grind =] lemma model4DualOpt_two : model4DualOpt 2 = 0 := rfl
@[simp, grind =] lemma model4DualOpt_three : model4DualOpt 3 = 0 := rfl
@[simp, grind =] lemma model4DualOpt_four : model4DualOpt 4 = 0 := rfl

/-- Exact annual LCOE objective value at `model4Opt`: `4842380151 / 5` (`968,476,030.20` USD). -/
theorem windSolarCost_dotProduct_model4Opt : windSolarCost ⬝ᵥ model4Opt = 4842380151 / 5 := by
  norm_num [windSolarCost_dotProduct]

/-- Integer part of the optimal LCOE cost `windSolarCost ⬝ᵥ model4Opt` is `968,476,030` USD. -/
theorem natFloor_model4Opt_cost : ⌊windSolarCost ⬝ᵥ model4Opt⌋₊ = 968476030 := by
  rw [windSolarCost_dotProduct_model4Opt, Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Exact capital construction cost at `model4Opt`: `14065961391 / 20` (`703,298,069.55` USD). -/
theorem windSolarCapitalRate_dotProduct_model4Opt :
    windSolarCapitalRate ⬝ᵥ model4Opt = 14065961391 / 20 := by
  norm_num [windSolarCapitalRate_dotProduct]

/-- Integer part of the pure-wind capital cost `windSolarCapitalRate ⬝ᵥ model4Opt` is
`703,298,069` USD. -/
theorem natFloor_model4Opt_capital : ⌊windSolarCapitalRate ⬝ᵥ model4Opt⌋₊ = 703298069 := by
  rw [windSolarCapitalRate_dotProduct_model4Opt, Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Exact annual carbon emissions at `model4Opt`: `127,336,663,230` g CO₂. -/
theorem windSolarEmissionsRate_dotProduct_model4Opt :
    windSolarEmissionsRate ⬝ᵥ model4Opt = 127336663230 := by
  norm_num [windSolarEmissionsRate_dotProduct]

/-- Integer part of the direct wind-turbine footprint (`7.46` ft²/MWh) at `model4Opt` equals
`191,133,100` ft². -/
theorem natFloor_model4Opt_direct_footprint : ⌊(7.46 : ℝ) * model4Opt 0⌋₊ = 191133100 := by
  rw [model4Opt_zero, Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Dual objective value at `model4DualOpt` equals `4842380151 / 5` (`968,476,030.20` USD). -/
theorem model4Rhs_dotProduct_model4DualOpt : model4Rhs ⬝ᵥ model4DualOpt = 4842380151 / 5 := by
  norm_num [dotProduct, sum_fin5]

/-- The pure-wind plan `model4Opt` is primal feasible for the annual wind–solar LP. -/
theorem isIneqPrimalFeasible_model4Opt :
    LinearProgramming.IsIneqPrimalFeasible model4Matrix model4Rhs model4Opt := by
  rw [isIneqPrimalFeasible_model4_iff]; norm_num

/-- The shadow-price vector `model4DualOpt` is dual feasible for the annual wind–solar LP. -/
theorem isIneqDualFeasible_model4DualOpt :
    LinearProgramming.IsIneqDualFeasible model4Matrix windSolarCost model4DualOpt := by
  rw [isIneqDualFeasible_model4_iff]; norm_num

/-- The pure-wind plan `model4Opt` is primal optimal for the annual wind–solar LP. -/
theorem isIneqPrimalOptimal_model4Opt :
    LinearProgramming.IsIneqPrimalOptimal model4Matrix model4Rhs windSolarCost model4Opt := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
  exact ⟨isIneqPrimalFeasible_model4Opt, model4DualOpt, isIneqDualFeasible_model4DualOpt,
    by rw [windSolarCost_dotProduct_model4Opt, model4Rhs_dotProduct_model4DualOpt]⟩

/-- The shadow-price vector `model4DualOpt` is dual optimal for the annual wind–solar LP. -/
theorem isIneqDualOptimal_model4DualOpt :
    LinearProgramming.IsIneqDualOptimal model4Matrix model4Rhs windSolarCost model4DualOpt :=
  ⟨isIneqDualFeasible_model4DualOpt, fun _ hy' ↦
    (LinearProgramming.ineq_weak_duality isIneqPrimalFeasible_model4Opt hy').trans_eq
      (by rw [windSolarCost_dotProduct_model4Opt, model4Rhs_dotProduct_model4DualOpt])⟩

/-- Pure wind generation `model4Opt = ![25621059, 0]` is the unique primal optimal solution of the
annual wind–solar linear program. -/
theorem isIneqPrimalOptimal_model4_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model4Matrix model4Rhs windSolarCost x ↔
      x = model4Opt := by
  refine ⟨fun hx ↦ ?_, fun hEq ↦ hEq ▸ isIneqPrimalOptimal_model4Opt⟩
  have hfeas := hx.isIneqPrimalFeasible; rw [isIneqPrimalFeasible_model4_iff] at hfeas
  have hle := hx.le_dotProduct isIneqPrimalFeasible_model4Opt
  rw [windSolarCost_dotProduct_model4Opt, windSolarCost_dotProduct] at hle
  funext j; fin_cases j <;> simp <;> linarith

/-- The infimal annual LCOE cost of the annual wind–solar LP equals `4842380151 / 5`
(`968,476,030.20` USD). -/
theorem sInf_model4_eq :
    sInf ((windSolarCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model4Matrix model4Rhs x}) =
      4842380151 / 5 := by
  rw [← isIneqPrimalOptimal_model4Opt.dotProduct_eq_sInf, windSolarCost_dotProduct_model4Opt]

/-- The supremal dual value of the annual wind–solar LP equals `4842380151 / 5`
(`968,476,030.20` USD). -/
theorem sSup_model4Dual_eq :
    sSup ((model4Rhs ⬝ᵥ ·) ''
      {y | LinearProgramming.IsIneqDualFeasible model4Matrix windSolarCost y}) =
      4842380151 / 5 := by
  rw [← isIneqDualOptimal_model4DualOpt.dotProduct_eq_sSup, model4Rhs_dotProduct_model4DualOpt]

/-! ### Minimum capital budget and project emissions feasibility thresholds -/

/-- Parametric right-hand side for the annual wind–solar LP with capital construction budget
`B` (in USD) in row `2`. -/
def model4RhsWithBudget (B : ℝ) : Fin 5 → ℝ :=
  ![25621059, -(3.578 * 10 ^ 12), -B, -47475469, -344900]

lemma model4RhsWithBudget_def (B : ℝ) :
    model4RhsWithBudget B = ![25621059, -(3.578 * 10 ^ 12), -B, -47475469, -344900] := rfl
@[simp, grind =] lemma model4RhsWithBudget_zero (B : ℝ) : model4RhsWithBudget B 0 = 25621059 := rfl
@[simp, grind =] lemma model4RhsWithBudget_one (B : ℝ) :
    model4RhsWithBudget B 1 = -(3.578 * 10 ^ 12) := rfl
@[simp, grind =] lemma model4RhsWithBudget_two (B : ℝ) : model4RhsWithBudget B 2 = -B := rfl
@[simp, grind =] lemma model4RhsWithBudget_three (B : ℝ) :
    model4RhsWithBudget B 3 = -47475469 := rfl
@[simp, grind =] lemma model4RhsWithBudget_four (B : ℝ) :
    model4RhsWithBudget B 4 = -344900 := rfl
lemma model4RhsWithBudget_two_billion : model4RhsWithBudget (2 * 10 ^ 9) = model4Rhs := rfl

/-- Primal feasibility characterization for the parametric capital-budget wind–solar LP. -/
@[simp high, grind =] theorem isIneqPrimalFeasible_model4WithBudget_iff {B : ℝ} {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithBudget B) x ↔
      25621059 ≤ x 0 + x 1 ∧
        4970 * x 0 + 45000 * x 1 ≤ 3.578 * 10 ^ 12 ∧
        27.45 * x 0 + 39.12 * x 1 ≤ B ∧
        x 0 ≤ 47475469 ∧ x 1 ≤ 344900 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [isIneqPrimalFeasible_model4Matrix_iff]; simp

/-- **Minimum Capital Budget Feasibility Theorem**: the annual wind–solar LP with capital budget
`B` is primal feasible iff `14065961391 / 20 ≤ B` (`703,298,069.55` USD). -/
theorem exists_isIneqPrimalFeasible_model4WithBudget_iff (B : ℝ) :
    (∃ x, LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithBudget B) x) ↔
      14065961391 / 20 ≤ B := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hB ↦ ⟨model4Opt, ?_⟩⟩
  · rw [isIneqPrimalFeasible_model4WithBudget_iff] at hx; linarith
  · rw [isIneqPrimalFeasible_model4WithBudget_iff]
    refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
    linarith [show (27.45 : ℝ) * model4Opt 0 + 39.12 * model4Opt 1 = 14065961391 / 20 by norm_num]

/-- Below the exact threshold `14065961391 / 20`, no feasible wind–solar plan exists. -/
theorem not_exists_isIneqPrimalFeasible_model4_of_budget_lt {B : ℝ} (hB : B < 14065961391 / 20) :
    ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithBudget B) x := by
  rw [exists_isIneqPrimalFeasible_model4WithBudget_iff]; linarith

/-- At or below the integer-truncated figure `703,298,069` USD, the annual wind–solar LP is
infeasible (`703,298,069 < 703,298,069.55 = 14065961391 / 20`). -/
theorem not_exists_isIneqPrimalFeasible_model4_of_budget_le {B : ℝ} (hB : B ≤ 703298069) :
    ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithBudget B) x :=
  not_exists_isIneqPrimalFeasible_model4_of_budget_lt (by linarith)

/-- **Cross-source capital cost lower bound (wind, solar, nuclear)**: whenever solar (`39.12`
USD/MWh) and nuclear (`70.8` USD/MWh) outputs are nonnegative and combined wind–solar–nuclear
generation meets `25,621,059` MWh, total capital cost is at least `14065961391 / 20` USD, with
equality iff `(x₁, x₂, x₃) = (25621059, 0, 0)`. -/
theorem wind_solar_nuclear_capital_ge_of_demand {x₁ x₂ x₃ : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hdem : 25621059 ≤ x₁ + x₂ + x₃) :
    14065961391 / 20 ≤ 27.45 * x₁ + 39.12 * x₂ + 70.8 * x₃ ∧
      (27.45 * x₁ + 39.12 * x₂ + 70.8 * x₃ = 14065961391 / 20 ↔
        x₁ = 25621059 ∧ x₂ = 0 ∧ x₃ = 0) := by
  refine ⟨by linarith, ⟨fun hEq ↦ ⟨by linarith, by linarith, by linarith⟩, ?_⟩⟩
  rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- Vector form of the cross-source capital cost lower bound over the nonnegative orthant
`x : Fin 3 → ℝ` (`0` wind `27.45`, `1` solar `39.12`, `2` nuclear `70.8`). -/
theorem windSolarNuclearCapital_ge_of_nonneg_sum {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hdem : 25621059 ≤ ∑ i, x i) :
    14065961391 / 20 ≤ 27.45 * x 0 + 39.12 * x 1 + 70.8 * x 2 := by
  rw [Fin.sum_univ_three] at hdem
  exact (wind_solar_nuclear_capital_ge_of_demand (hx 1) (hx 2) hdem).1

/-- **Geothermal capital-cost exception**: because geothermal levelized capital cost (`21.8`
USD/MWh) is strictly below wind (`27.45` USD/MWh), meeting `25,621,059` MWh via geothermal energy
costs `2792695431 / 5` (`558,539,086.20` USD), strictly below `14065961391 / 20`. -/
theorem geothermal_capital_lt_wind_min_budget : (21.8 : ℝ) * 25621059 < 14065961391 / 20 := by
  norm_num

/-- Sharpness witness for the geothermal exception: there exist nonnegative wind, solar, nuclear,
and geothermal outputs meeting `25,621,059` MWh whose combined capital cost is strictly below the
wind–solar–nuclear floor `14065961391 / 20`. -/
theorem exists_with_geothermal_capital_lt_wind_min_budget :
    ∃ x₁ x₂ x₃ x₄ : ℝ,
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ 0 ≤ x₄ ∧ 25621059 ≤ x₁ + x₂ + x₃ + x₄ ∧
        27.45 * x₁ + 39.12 * x₂ + 70.8 * x₃ + 21.8 * x₄ < 14065961391 / 20 :=
  ⟨0, 0, 0, 25621059, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- Parametric right-hand side for the annual wind–solar LP with annual carbon emissions cap `M`
(in g CO₂) in row `1`. -/
def model4RhsWithEmissions (M : ℝ) : Fin 5 → ℝ :=
  ![25621059, -M, -(2 * 10 ^ 9), -47475469, -344900]

lemma model4RhsWithEmissions_def (M : ℝ) :
    model4RhsWithEmissions M = ![25621059, -M, -(2 * 10 ^ 9), -47475469, -344900] := rfl
@[simp, grind =] lemma model4RhsWithEmissions_zero (M : ℝ) :
    model4RhsWithEmissions M 0 = 25621059 := rfl
@[simp, grind =] lemma model4RhsWithEmissions_one (M : ℝ) : model4RhsWithEmissions M 1 = -M := rfl
@[simp, grind =] lemma model4RhsWithEmissions_two (M : ℝ) :
    model4RhsWithEmissions M 2 = -(2 * 10 ^ 9) := rfl
@[simp, grind =] lemma model4RhsWithEmissions_three (M : ℝ) :
    model4RhsWithEmissions M 3 = -47475469 := rfl
@[simp, grind =] lemma model4RhsWithEmissions_four (M : ℝ) :
    model4RhsWithEmissions M 4 = -344900 := rfl
lemma model4RhsWithEmissions_default :
    model4RhsWithEmissions (3.578 * 10 ^ 12) = model4Rhs := rfl

/-- Primal feasibility characterization for the parametric emissions-cap wind–solar LP. -/
@[simp high, grind =] theorem isIneqPrimalFeasible_model4WithEmissions_iff {M : ℝ} {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithEmissions M) x ↔
      25621059 ≤ x 0 + x 1 ∧
        4970 * x 0 + 45000 * x 1 ≤ M ∧
        27.45 * x 0 + 39.12 * x 1 ≤ 2 * 10 ^ 9 ∧
        x 0 ≤ 47475469 ∧ x 1 ≤ 344900 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [isIneqPrimalFeasible_model4Matrix_iff]; simp

/-- **Minimum Project Emissions Feasibility Theorem**: the annual wind–solar LP with emissions cap
`M` is primal feasible iff `127,336,663,230 ≤ M` (in g CO₂). -/
theorem exists_isIneqPrimalFeasible_model4WithEmissions_iff (M : ℝ) :
    (∃ x, LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithEmissions M) x) ↔
      127336663230 ≤ M := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hM ↦ ⟨model4Opt, ?_⟩⟩
  · rw [isIneqPrimalFeasible_model4WithEmissions_iff] at hx; linarith
  · rw [isIneqPrimalFeasible_model4WithEmissions_iff]
    refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    linarith [show (4970 : ℝ) * model4Opt 0 + 45000 * model4Opt 1 = 127336663230 by norm_num]

/-- Strictly below `127,336,663,230` g CO₂, no feasible wind–solar plan exists. -/
theorem not_exists_isIneqPrimalFeasible_model4_of_emissions_lt {M : ℝ} (hM : M < 127336663230) :
    ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible model4Matrix (model4RhsWithEmissions M) x := by
  rw [exists_isIneqPrimalFeasible_model4WithEmissions_iff]; linarith

/-- Parametric clean-source emissions lower bound: for any demand `E` met with nonnegative solar
(`45,000`), nuclear (`49,000`), and geothermal (`38,000`) generation alongside wind (`4,970`),
total emissions are at least `4970 * E`. -/
theorem four_source_emissions_ge_mul_of_le_sum {E x₁ x₂ x₃ x₄ : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hdem : E ≤ x₁ + x₂ + x₃ + x₄) :
    4970 * E ≤ 4970 * x₁ + 45000 * x₂ + 49000 * x₃ + 38000 * x₄ := by linarith

/-- **Universal Clean-Source Emissions Lower Bound** (with full nuclear fuel-cycle and construction
rate `49,000` g CO₂/MWh): whenever solar (`45,000`), nuclear (`49,000`), and geothermal (`38,000`)
outputs are nonnegative and combined wind–solar–nuclear–geothermal generation meets `25,621,059`
MWh, total carbon emissions are at least `127,336,663,230` g CO₂. -/
theorem four_source_emissions_ge_min_of_demand {x₁ x₂ x₃ x₄ : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hdem : 25621059 ≤ x₁ + x₂ + x₃ + x₄) :
    127336663230 ≤ 4970 * x₁ + 45000 * x₂ + 49000 * x₃ + 38000 * x₄ := by
  linarith [four_source_emissions_ge_mul_of_le_sum hx₂ hx₃ hx₄ hdem]

/-- Minimum emissions `127,336,663,230` g CO₂ under nonnegative solar, nuclear (`49,000`
g CO₂/MWh), and geothermal outputs meeting `25,621,059` MWh occur iff pure wind
`x₁ = 25621059, x₂ = 0, x₃ = 0, x₄ = 0` is used. -/
theorem four_source_emissions_eq_min_iff {x₁ x₂ x₃ x₄ : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hdem : 25621059 ≤ x₁ + x₂ + x₃ + x₄) :
    4970 * x₁ + 45000 * x₂ + 49000 * x₃ + 38000 * x₄ = 127336663230 ↔
      x₁ = 25621059 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  refine ⟨fun hEq ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num

/-- Vector form of the universal clean-source emissions lower bound and uniqueness over the
nonnegative orthant `x : Fin 4 → ℝ` (`0` wind `4,970`, `1` solar `45,000`, `2` nuclear `49,000`,
`3` geothermal `38,000`). -/
theorem fourSourceEmissions_ge_of_nonneg_sum {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hdem : 25621059 ≤ ∑ i, x i) :
    127336663230 ≤ 4970 * x 0 + 45000 * x 1 + 49000 * x 2 + 38000 * x 3 ∧
      (4970 * x 0 + 45000 * x 1 + 49000 * x 2 + 38000 * x 3 = 127336663230 ↔
        x 0 = 25621059 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) := by
  rw [Fin.sum_univ_four] at hdem
  exact ⟨four_source_emissions_ge_min_of_demand (hx 1) (hx 2) (hx 3) hdem,
    four_source_emissions_eq_min_iff (hx 1) (hx 2) (hx 3) hdem⟩

/-- **Universal Clean-Source Emissions Lower Bound** (with baseline nuclear rate `42,200`
g CO₂/MWh): over the nonnegative orthant `x : Fin 4 → ℝ`, any clean/renewable generation mix
meeting `25,621,059` MWh satisfies `127,336,663,230 ≤ table2CleanEmissions ⬝ᵥ x`, with equality iff
pure wind `![25621059, 0, 0, 0]` is used. -/
theorem table2CleanEmissions_ge_min_and_eq_iff {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hdem : 25621059 ≤ ∑ i, x i) :
    127336663230 ≤ table2CleanEmissions ⬝ᵥ x ∧
      (table2CleanEmissions ⬝ᵥ x = 127336663230 ↔ x = ![25621059, 0, 0, 0]) := by
  rw [Fin.sum_univ_four] at hdem; rw [table2CleanEmissions_dotProduct]
  have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  refine ⟨by linarith, ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]; norm_num⟩⟩
  funext i; fin_cases i <;> simp <;> linarith

end Papers.arxiv_2311_15820
